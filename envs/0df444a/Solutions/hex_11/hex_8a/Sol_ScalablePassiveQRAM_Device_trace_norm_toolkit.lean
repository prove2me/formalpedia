-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.trace_norm_toolkit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:01:56.728219+00:00
-- url     : https://prove2.me/submissions/04a0e906-9149-4f58-8d8f-bf2aab0ac263

import Theorems.hex_f3.hex_ef.Thm_WildeQIT_DiamondDist_property_9_1_6
import Theorems.hex_b2.hex_5e.Thm_WildeQIT_DiamondDist_property_9_1_4
import Theorems.hex_c3.hex_0d.Thm_WildeQIT_Gentle_lemma_9_4_2
import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker
set_option synthInstance.maxSize 10000
noncomputable section

namespace INFRA_TN
open Matrix WildeQIT

section sq
variable {n : Type} [Fintype n] [DecidableEq n]

lemma tn_le_of_unitary (M U : Matrix n n ℂ) (hU : U ∈ unitaryGroup n ℂ) :
    ‖(M * U).trace‖ ≤ traceNorm M :=
  (WildeQIT.DiamondDist.property_9_1_6 M).2 ⟨U, hU, rfl⟩

lemma tn_eq_attained (M : Matrix n n ℂ) :
    ∃ U ∈ unitaryGroup n ℂ, traceNorm M = ‖(M * U).trace‖ :=
  (WildeQIT.DiamondDist.property_9_1_6 M).1

lemma tn_nonneg (M : Matrix n n ℂ) : 0 ≤ traceNorm M :=
  le_trans (norm_nonneg _) (tn_le_of_unitary M 1 (one_mem _))

lemma tn_add (M N : Matrix n n ℂ) : traceNorm (M + N) ≤ traceNorm M + traceNorm N := by
  obtain ⟨U, hU, h⟩ := tn_eq_attained (M + N)
  rw [h, Matrix.add_mul, trace_add]
  exact (norm_add_le _ _).trans (add_le_add (tn_le_of_unitary M U hU) (tn_le_of_unitary N U hU))

lemma tn_smul (c : ℂ) (M : Matrix n n ℂ) : traceNorm (c • M) = ‖c‖ * traceNorm M := by
  apply le_antisymm
  · obtain ⟨U, hU, h⟩ := tn_eq_attained (c • M)
    rw [h, Matrix.smul_mul, trace_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (tn_le_of_unitary M U hU) (norm_nonneg _)
  · obtain ⟨U, hU, h⟩ := tn_eq_attained M
    rw [h, ← norm_smul, ← trace_smul, ← Matrix.smul_mul]
    exact tn_le_of_unitary _ U hU

lemma tn_density (ρ : Matrix n n ℂ) (h : IsDensityOperator ρ) : traceNorm ρ = 1 := by
  unfold traceNorm
  have h0 : (0 : Matrix n n ℂ) ≤ ρ := h.1.nonneg
  rw [h.1.isHermitian.eq, CFC.sqrt_mul_self ρ h0, h.2]
  simp

lemma proj_trace_nonneg (Q ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) :
    0 ≤ (Q * ρ).trace.re := by
  have e : (Q * ρ).trace = (Q * ρ * Qᴴ).trace := by
    rw [hQ, trace_mul_comm (Q * ρ) Q, ← Matrix.mul_assoc, hQQ]
  rw [e]
  exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same Q).trace_nonneg).1

lemma tn_gentle (ρ P : Matrix n n ℂ) (hρ : IsDensityOperator ρ) (hP : Pᴴ = P) (hPP : P * P = P) :
    traceNorm (ρ - P * ρ * P) ≤ 2 * Real.sqrt (1 - (P * ρ).trace.re) := by
  have hPpsd : P.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self P
    rwa [hP, hPP] at this
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hP]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel
  have hQ : (1 - P).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (1 - P)
    rwa [hQh, hQQ] at this
  have hsq : CFC.sqrt P = P := by
    have h0 : (0 : Matrix n n ℂ) ≤ P := hPpsd.nonneg
    conv_lhs => rw [← hPP]
    exact CFC.sqrt_mul_self P h0
  have h1 : 0 ≤ (P * ρ).trace.re := proj_trace_nonneg P ρ hρ.1 hP hPP
  have h2 : 0 ≤ ((1 - P) * ρ).trace.re := proj_trace_nonneg (1 - P) ρ hρ.1 hQh hQQ
  have h3 : ((1 - P) * ρ).trace.re = 1 - (P * ρ).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hρ.2, Complex.sub_re, Complex.one_re]
  have := WildeQIT.Gentle.lemma_9_4_2 ρ P hρ hPpsd hQ (1 - (P * ρ).trace.re)
    (by linarith) (by linarith) (by linarith)
  rwa [hsq] at this

end sq

section ptr
variable {a r : Type} [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r]

lemma kron_one_unitary (U : Matrix a a ℂ) (hU : U ∈ unitaryGroup a ℂ) :
    U ⊗ₖ (1 : Matrix r r ℂ) ∈ unitaryGroup (a × r) ℂ := by
  rw [mem_unitaryGroup_iff'] at *
  rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← star_eq_conjTranspose, hU, Matrix.one_mul, one_kronecker_one]

lemma one_kron_unitary (U : Matrix r r ℂ) (hU : U ∈ unitaryGroup r ℂ) :
    (1 : Matrix a a ℂ) ⊗ₖ U ∈ unitaryGroup (a × r) ℂ := by
  rw [mem_unitaryGroup_iff'] at *
  rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← star_eq_conjTranspose, hU, Matrix.one_mul, one_kronecker_one]

lemma trace_ptrR_mul (X : Matrix (a × r) (a × r) ℂ) (U : Matrix a a ℂ) :
    (partialTraceRight X * U).trace = (X * (U ⊗ₖ (1 : Matrix r r ℂ))).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceRight, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact Finset.sum_comm

lemma trace_ptrL_mul (X : Matrix (a × r) (a × r) ℂ) (U : Matrix r r ℂ) :
    (partialTraceLeft X * U).trace = (X * ((1 : Matrix a a ℂ) ⊗ₖ U)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceLeft, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [Finset.sum_comm]

lemma tn_ptrR (X : Matrix (a × r) (a × r) ℂ) : traceNorm (partialTraceRight X) ≤ traceNorm X := by
  obtain ⟨U, hU, h⟩ := tn_eq_attained (partialTraceRight X)
  rw [h, trace_ptrR_mul]
  exact tn_le_of_unitary X _ (kron_one_unitary U hU)

lemma tn_ptrL (X : Matrix (a × r) (a × r) ℂ) : traceNorm (partialTraceLeft X) ≤ traceNorm X := by
  obtain ⟨U, hU, h⟩ := tn_eq_attained (partialTraceLeft X)
  rw [h, trace_ptrL_mul]
  exact tn_le_of_unitary X _ (one_kron_unitary U hU)

end ptr

section chan
lemma star_ite_c (p : Prop) [Decidable p] (x y : ℂ) :
    star (if p then x else y) = if p then star x else star y := by
  split_ifs <;> rfl

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Stinespring isometry of a Kraus channel. -/
def stine (N : QChannel a b) : Matrix (b × N.ι) a ℂ := Matrix.of fun p x => N.K p.2 p.1 x

lemma stine_isom (N : QChannel a b) : (stine N)ᴴ * stine N = 1 := by
  rw [← N.complete]
  ext x x'
  simp only [stine, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_comm

lemma apply_eq_ptr (N : QChannel a b) (M : Matrix a a ℂ) :
    N.apply M = partialTraceRight (stine N * M * (stine N)ᴴ) := by
  ext y y'
  simp only [QChannel.apply, partialTraceRight, stine, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.of_apply, Matrix.conjTranspose_apply]

lemma tn_channel (N : QChannel a b) (M : Matrix a a ℂ) : traceNorm (N.apply M) ≤ traceNorm M := by
  classical
  rw [apply_eq_ptr]
  calc _ ≤ traceNorm (stine N * M * (stine N)ᴴ) := tn_ptrR _
    _ = traceNorm M :=
      WildeQIT.DiamondDist.property_9_1_4 M (stine N) (stine N) (stine_isom N) (stine_isom N)

lemma channel_density (N : QChannel a b) (ρ : Matrix a a ℂ) (h : IsDensityOperator ρ) :
    IsDensityOperator (N.apply ρ) := by
  refine ⟨?_, ?_⟩
  · unfold QChannel.apply
    exact posSemidef_sum _ (fun i _ => h.1.mul_mul_conjTranspose_same (N.K i))
  · unfold QChannel.apply
    rw [trace_sum]
    simp_rw [trace_mul_comm (N.K _ * ρ), ← Matrix.mul_assoc]
    rw [← trace_sum, ← Finset.sum_mul, N.complete, Matrix.one_mul, h.2]

variable (r : Type) [Fintype r] [DecidableEq r]

/-- The channel `id_r ⊗ N`. -/
def extCh (N : QChannel a b) : QChannel (r × a) (r × b) where
  ι := N.ι
  K i := (1 : Matrix r r ℂ) ⊗ₖ N.K i
  complete := by
    ext ⟨u1, u2⟩ ⟨v1, v2⟩
    have := congrFun (congrFun N.complete u2) v2
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at this
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, star_ite_c, star_one,
      star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Prod.mk.injEq]
    by_cases h : u1 = v1
    · subst h
      simp only [true_and]
      simp (config := {contextual := true}) only [ite_true, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ]
      rw [this, Matrix.one_apply]
    · have h' : ¬ v1 = u1 := fun e => h e.symm
      simp [h, h']

lemma extend_apply (N : QChannel a b) (M : Matrix (r × a) (r × a) ℂ) :
    ScalablePassiveQRAM.Device.extend N.apply M = (extCh r N).apply M := by
  ext u v
  simp only [ScalablePassiveQRAM.Device.extend, QChannel.apply, extCh, Matrix.mul_apply,
    Matrix.sum_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, star_ite_c, star_one, star_zero, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rfl

end chan

section pure
variable {a : Type} [Fintype a] [DecidableEq a]

lemma sum_sq_norm (w : a → ℂ) : ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [RCLike.star_def, Complex.conj_mul']

lemma unitary_sum_sq (U : Matrix a a ℂ) (hU : U ∈ unitaryGroup a ℂ) (u : a → ℂ) :
    ∑ i, ‖(U *ᵥ u) i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  have h : star (U *ᵥ u) ⬝ᵥ (U *ᵥ u) = star u ⬝ᵥ u := by
    rw [mem_unitaryGroup_iff'] at hU
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, hU, vecMul_one]
  exact_mod_cast (sum_sq_norm (U *ᵥ u)).trans (h.trans (sum_sq_norm u).symm)

lemma tn_rank_one (u v : a → ℂ) :
    traceNorm (vecMulVec u (star v)) ≤
      Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  obtain ⟨U, hU, h⟩ := tn_eq_attained (vecMulVec u (star v))
  rw [h]
  have htr : (vecMulVec u (star v) * U).trace = ∑ i, star (v i) * (U *ᵥ u) i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct,
      Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  rw [htr]
  calc ‖∑ i, star (v i) * (U *ᵥ u) i‖ ≤ ∑ i, ‖v i‖ * ‖(U *ᵥ u) i‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp [norm_mul]
    _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖(U *ᵥ u) i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by rw [unitary_sum_sq U hU u, mul_comm]

lemma tn_pure (ψ φ : a → ℂ) :
    traceNorm (vecMulVec ψ (star ψ) - vecMulVec φ (star φ)) ≤
      (Real.sqrt (∑ i, ‖ψ i‖ ^ 2) + Real.sqrt (∑ i, ‖φ i‖ ^ 2)) *
        Real.sqrt (∑ i, ‖ψ i - φ i‖ ^ 2) := by
  have e : vecMulVec ψ (star ψ) - vecMulVec φ (star φ) =
      vecMulVec ψ (star (ψ - φ)) + vecMulVec (ψ - φ) (star φ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Pi.sub_apply,
      star_sub]
    ring
  rw [e]
  refine (tn_add _ _).trans ?_
  have h1 := tn_rank_one ψ (ψ - φ)
  have h2 := tn_rank_one (ψ - φ) φ
  simp only [Pi.sub_apply] at h1 h2
  rw [add_mul]
  linarith [mul_comm (Real.sqrt (∑ i, ‖ψ i - φ i‖ ^ 2)) (Real.sqrt (∑ i, ‖φ i‖ ^ 2))]

end pure

end INFRA_TN

section
local instance infraTNsolDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance infraTNsolDecidableEq (a : Type) : DecidableEq a := Classical.decEq a
open ScalablePassiveQRAM.Device

theorem solution :
    (∀ {a : Type} [Fintype a] [DecidableEq a] (M N : Op a),
      WildeQIT.traceNorm (M + N) ≤ WildeQIT.traceNorm M + WildeQIT.traceNorm N) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (c : ℂ) (M : Op a),
      WildeQIT.traceNorm (c • M) = ‖c‖ * WildeQIT.traceNorm M) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (M : Op a), 0 ≤ WildeQIT.traceNorm M) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (ρ : Op a), WildeQIT.IsDensityOperator ρ →
      WildeQIT.traceNorm ρ = 1) ∧
    (∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (N : WildeQIT.QChannel a b) (M : Op a), WildeQIT.traceNorm (N.apply M) ≤ WildeQIT.traceNorm M) ∧
    (∀ {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
      (N : WildeQIT.QChannel a b) (M : Op (r × a)),
      WildeQIT.traceNorm (extend N.apply M) ≤ WildeQIT.traceNorm M ∧
      (WildeQIT.IsDensityOperator M → WildeQIT.IsDensityOperator (extend N.apply M))) ∧
    (∀ {a r : Type} [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r] (M : Op (a × r)),
      WildeQIT.traceNorm (WildeQIT.partialTraceRight M) ≤ WildeQIT.traceNorm M ∧
      WildeQIT.traceNorm (WildeQIT.partialTraceLeft M) ≤ WildeQIT.traceNorm M) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (ψ φ : a → ℂ),
      WildeQIT.traceNorm (Matrix.vecMulVec ψ (star ψ) - Matrix.vecMulVec φ (star φ)) ≤
        (Real.sqrt (∑ i, ‖ψ i‖^2) + Real.sqrt (∑ i, ‖φ i‖^2)) * Real.sqrt (∑ i, ‖ψ i - φ i‖^2)) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (ρ P : Op a), WildeQIT.IsDensityOperator ρ →
      P.conjTranspose = P → P * P = P →
      WildeQIT.traceNorm (ρ - P * ρ * P) ≤ 2 * Real.sqrt (1 - (P * ρ).trace.re)) := by
  refine ⟨fun M N => INFRA_TN.tn_add M N, fun c M => INFRA_TN.tn_smul c M,
    fun M => INFRA_TN.tn_nonneg M, fun ρ h => INFRA_TN.tn_density ρ h,
    fun N M => INFRA_TN.tn_channel N M, ?_, ?_, fun ψ φ => INFRA_TN.tn_pure ψ φ,
    fun ρ P h hP hPP => INFRA_TN.tn_gentle ρ P h hP hPP⟩
  · intro a b r _ _ _ _ _ _ N M
    have e := INFRA_TN.extend_apply r N M
    refine ⟨?_, ?_⟩
    · rw [e]
      convert INFRA_TN.tn_channel (INFRA_TN.extCh r N) M using 2
    · intro h
      rw [e]
      convert INFRA_TN.channel_density (INFRA_TN.extCh r N) M ?_ using 2
      convert h using 2
  · intro a r _ _ _ _ M
    exact ⟨by convert INFRA_TN.tn_ptrR M using 2, by convert INFRA_TN.tn_ptrL M using 2⟩

end
