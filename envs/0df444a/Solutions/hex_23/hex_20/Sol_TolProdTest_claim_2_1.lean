-- Prove2me | solution 1 for TolProdTest.claim_2_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:48:26.075483+00:00
-- url     : https://prove2.me/submissions/4a714740-07de-4c89-a900-29fbe59554ae

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_ff.hex_43.Def_TolProdTest_zk
import Definitions.hex_32.hex_a2.Def_TolProdTest_fprod

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

open TolProdTest

namespace Claim21Aux

/-- Rectangular tensor power `A^{⊗k}`. -/
def tp {α β : Type} (A : Matrix α β ℂ) (k : ℕ) : Matrix (Fin k → α) (Fin k → β) ℂ :=
  fun x y => ∏ j, A (x j) (y j)

lemma tp_mul {α β γ : Type} [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) (B : Matrix β γ ℂ)
    (k : ℕ) : tp (A * B) k = tp A k * tp B k := by
  ext x z
  simp only [tp, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma tp_conjTranspose {α β : Type} (A : Matrix α β ℂ) (k : ℕ) : tp Aᴴ k = (tp A k)ᴴ := by
  ext x y
  simp [tp, Matrix.conjTranspose_apply, star_prod]

lemma tensorPow_psd {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (k : ℕ) : (ShadowTomography.UpperBound.tensorPow ρ k).PosSemidef := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hρ
  let B : Matrix (Fin m) ι ℂ := Matrix.of fun i x => star (v i x)
  have hB : ρ = Bᴴ * B := by
    rw [hv]; ext x y
    simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply, B,
      Matrix.of_apply, Pi.star_apply, star_star]
  have : ShadowTomography.UpperBound.tensorPow ρ k = (tp B k)ᴴ * tp B k := by
    rw [← tp_conjTranspose, ← tp_mul, ← hB]; rfl
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

variable {S : Type} [Fintype S] [DecidableEq S] {d k : ℕ}

/-- The basis map of `regPermOp τ`: copy `j` of site `i` receives copy `(τ i)⁻¹ j`. -/
def pf (τ : S → Equiv.Perm (Fin k)) (y : Fin k → S → Fin d) : Fin k → S → Fin d :=
  fun j i => y ((τ i).symm j) i

omit [Fintype S] [DecidableEq S] in
lemma regPermOp_eq [Fintype S] [DecidableEq S] (τ : S → Equiv.Perm (Fin k)) :
    regPermOp d τ = Matrix.of (fun x y => if x = pf τ y then (1 : ℂ) else 0) := rfl

omit [Fintype S] [DecidableEq S] in
lemma pf_mul (τ σ : S → Equiv.Perm (Fin k)) (z : Fin k → S → Fin d) :
    pf τ (pf σ z) = pf (τ * σ) z := by
  funext j i
  simp [pf, Equiv.Perm.mul_def]

omit [Fintype S] [DecidableEq S] in
lemma pf_one (z : Fin k → S → Fin d) : pf (1 : S → Equiv.Perm (Fin k)) z = z := by
  funext j i; rfl

omit [Fintype S] [DecidableEq S] in
lemma pf_inv_pf (τ : S → Equiv.Perm (Fin k)) (y : Fin k → S → Fin d) : pf τ⁻¹ (pf τ y) = y := by
  rw [pf_mul, inv_mul_cancel, pf_one]

omit [Fintype S] [DecidableEq S] in
lemma pf_pf_inv (τ : S → Equiv.Perm (Fin k)) (y : Fin k → S → Fin d) : pf τ (pf τ⁻¹ y) = y := by
  rw [pf_mul, mul_inv_cancel, pf_one]

lemma regPermOp_mul (τ σ : S → Equiv.Perm (Fin k)) :
    regPermOp d τ * regPermOp d σ = regPermOp d (τ * σ) := by
  ext x z
  rw [regPermOp_eq, regPermOp_eq, regPermOp_eq]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (pf σ z)]
  · simp [pf_mul]
  · intro y _ hy; simp [hy]
  · simp

lemma regPermOp_conjTranspose (τ : S → Equiv.Perm (Fin k)) :
    (regPermOp d τ)ᴴ = regPermOp d τ⁻¹ := by
  ext x y
  rw [regPermOp_eq, regPermOp_eq]
  simp only [conjTranspose_apply, of_apply]
  have hiff : (y = pf τ x) ↔ (x = pf τ⁻¹ y) := by
    constructor
    · rintro rfl; rw [pf_inv_pf]
    · rintro rfl; rw [pf_pf_inv]
  by_cases h : x = pf τ⁻¹ y
  · rw [if_pos (hiff.2 h), if_pos h, star_one]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, star_zero]

/-- `v^{⊗k}`. -/
def wv {X : Type} (v : X → ℂ) (k : ℕ) : (Fin k → X) → ℂ := fun x => ∏ j, v (x j)

lemma regPermOp_mulVec_prod (τ : S → Equiv.Perm (Fin k)) (π : S → Fin d → ℂ) :
    regPermOp d τ *ᵥ wv (prodVec π) k = wv (prodVec π) k := by
  funext x
  rw [regPermOp_eq]
  simp only [mulVec, dotProduct, of_apply]
  rw [Finset.sum_eq_single (pf τ⁻¹ x)]
  · rw [pf_pf_inv, if_pos rfl, one_mul]
    simp only [wv, prodVec, pf]
    rw [Finset.prod_comm]
    conv_rhs => rw [Finset.prod_comm]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact Equiv.prod_comp ((τ⁻¹ i).symm) (fun j => π i (x j i))
  · intro y _ hy
    have : x ≠ pf τ y := by
      intro h; apply hy; rw [h, pf_inv_pf]
    simp [this]
  · simp

lemma qk_eq : qk S d k = ((k.factorial : ℂ) ^ Fintype.card S)⁻¹ •
    ∑ σ : S → Equiv.Perm (Fin k), regPermOp d σ := by
  simp [qk, symProjBlocks, symProjOn]

lemma card_perms : (Fintype.card (S → Equiv.Perm (Fin k)) : ℂ) = (k.factorial : ℂ) ^ Fintype.card S := by
  simp [Fintype.card_perm]

lemma sum_mul_sum : (∑ σ : S → Equiv.Perm (Fin k), regPermOp d σ) *
    (∑ σ : S → Equiv.Perm (Fin k), regPermOp d σ) =
    (Fintype.card (S → Equiv.Perm (Fin k)) : ℂ) • ∑ σ : S → Equiv.Perm (Fin k), regPermOp d σ := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, regPermOp_mul]
  have : ∀ σ : S → Equiv.Perm (Fin k), ∑ τ, regPermOp d (σ * τ) = ∑ τ, regPermOp d τ := by
    intro σ
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => rfl)
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]

omit [DecidableEq S] in
lemma fact_ne : ((k.factorial : ℂ) ^ Fintype.card S) ≠ 0 := by
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  exact pow_ne_zero _ this

lemma qk_idem : qk S d k * qk S d k = qk S d k := by
  rw [qk_eq, Matrix.smul_mul, Matrix.mul_smul, sum_mul_sum, card_perms, smul_smul, smul_smul]
  congr 1
  field_simp [fact_ne (S := S) (k := k)]

lemma qk_herm : (qk S d k)ᴴ = qk S d k := by
  rw [qk_eq, conjTranspose_smul, conjTranspose_sum]
  simp_rw [regPermOp_conjTranspose]
  congr 1
  · simp [star_inv₀]
  · exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun τ => rfl)

lemma qk_fix (π : S → Fin d → ℂ) : qk S d k *ᵥ wv (prodVec π) k = wv (prodVec π) k := by
  rw [qk_eq, smul_mulVec, sum_mulVec]
  simp_rw [regPermOp_mulVec_prod]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, card_perms, smul_smul,
    inv_mul_cancel₀ (fact_ne (S := S) (k := k)), one_smul]

/-- The trace of `Q R` dominates the expectation of `R` in a unit vector fixed by the projector `Q`. -/
lemma quad_le_trace {ι : Type} [Fintype ι] [DecidableEq ι] (Q R : Matrix ι ι ℂ) (w : ι → ℂ)
    (hQh : Qᴴ = Q) (hQQ : Q * Q = Q) (hQw : Q *ᵥ w = w) (hw : star w ⬝ᵥ w = 1)
    (hR : R.PosSemidef) : (star w ⬝ᵥ (R *ᵥ w)).re ≤ (Q * R).trace.re := by
  set W := vecMulVec w (star w) with hW
  set P := Q - W with hP
  have hQW : Q * W = W := by rw [hW, mul_vecMulVec, hQw]
  have hWQ : W * Q = W := by
    rw [hW, vecMulVec_mul]
    congr 1
    have := star_mulVec Q w
    rw [hQw, hQh] at this
    exact this.symm
  have hWW : W * W = W := by
    rw [hW, vecMulVec_mul_vecMulVec, hw, one_smul]
  have hPP : P * P = P := by
    rw [hP, sub_mul, mul_sub, mul_sub, hQQ, hQW, hWQ, hWW]; abel
  have hPh : Pᴴ = P := by
    rw [hP, conjTranspose_sub, hQh, hW, conjTranspose_vecMulVec, star_star]
  have htrW : (W * R).trace = star w ⬝ᵥ (R *ᵥ w) := by
    rw [hW, vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec]
  have htrP : 0 ≤ (P * R).trace.re := by
    have h1 : (P * R).trace = (Pᴴ * R * P).trace := by
      rw [hPh]
      calc (P * R).trace = (P * P * R).trace := by rw [hPP]
        _ = (P * (P * R)).trace := by rw [Matrix.mul_assoc]
        _ = ((P * R) * P).trace := Matrix.trace_mul_comm _ _
    have h2 := (hR.conjTranspose_mul_mul_same P).trace_nonneg
    rw [h1]
    exact (Complex.nonneg_iff.1 h2).1
  have hsplit : Q * R = P * R + W * R := by rw [hP, sub_mul]; abel
  rw [hsplit, trace_add, Complex.add_re, htrW]
  linarith

lemma quad_tp {X : Type} [Fintype X] [DecidableEq X] (ρ : Matrix X X ℂ) (v : X → ℂ) (k : ℕ) :
    star (wv v k) ⬝ᵥ (ShadowTomography.UpperBound.tensorPow ρ k *ᵥ wv v k) =
      (star v ⬝ᵥ (ρ *ᵥ v)) ^ k := by
  set F : X × X → ℂ := fun p => star (v p.1) * ρ p.1 p.2 * v p.2 with hF
  have h1 : star v ⬝ᵥ (ρ *ᵥ v) = ∑ p : X × X, F p := by
    simp only [hF, dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum, Pi.star_apply,
      mul_assoc]
  have h2 : star (wv v k) ⬝ᵥ (ShadowTomography.UpperBound.tensorPow ρ k *ᵥ wv v k) =
      ∑ x : Fin k → X, ∑ y : Fin k → X, ∏ j, F (x j, y j) := by
    simp only [hF, dotProduct, mulVec, wv, ShadowTomography.UpperBound.tensorPow, Pi.star_apply,
      star_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  have h3 : ∑ x : Fin k → X, ∑ y : Fin k → X, ∏ j, F (x j, y j) =
      ∑ z : Fin k → X × X, ∏ j, F (z j) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => X) (fun _ => X))
      (fun z => ∏ j, F (z j)) (fun p => ∏ j, F (p.1 j, p.2 j)) (fun z => rfl)).symm
  rw [h2, h3, h1, ← Fin.prod_const, Fintype.prod_sum]

lemma wv_norm {X : Type} [Fintype X] (v : X → ℂ) (k : ℕ) (hv : star v ⬝ᵥ v = 1) :
    star (wv v k) ⬝ᵥ wv v k = 1 := by
  have : star (wv v k) ⬝ᵥ wv v k = (star v ⬝ᵥ v) ^ k := by
    simp only [dotProduct, wv, Pi.star_apply, star_prod]
    rw [← Fin.prod_const, Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.prod_mul_distrib]
  rw [this, hv, one_pow]

lemma prodVec_norm (π : S → Fin d → ℂ) (hπ : ∀ i, IsUnitVec (π i)) :
    star (prodVec π) ⬝ᵥ prodVec π = 1 := by
  simp only [dotProduct, prodVec, Pi.star_apply, star_prod]
  have : ∀ x : S → Fin d, (∏ i, star (π i (x i))) * ∏ i, π i (x i) =
      ∏ i, (star (π i (x i)) * π i (x i)) := fun x => (Finset.prod_mul_distrib).symm
  simp_rw [this]
  rw [← Fintype.prod_sum (fun i a => star (π i a) * π i a)]
  apply Finset.prod_eq_one
  intro i _
  have h := hπ i
  unfold IsUnitVec at h
  have : ∑ a, star (π i a) * π i a = ((∑ a, ‖π i a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Complex.star_def, Complex.conj_mul']
  rw [this, h]; simp

end Claim21Aux

open Claim21Aux

theorem solution {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (k : ℕ) (hk : 2 ≤ k)
    (ρ : Matrix (Config n d) (Config n d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    fprod ρ ^ k ≤ zk ρ k := by
  have hR := tensorPow_psd ρ hρ.1 k
  have hzk : zk ρ k = (qk (Fin n) d k * ShadowTomography.UpperBound.tensorPow ρ k).trace.re := rfl
  have hbound : ∀ π : Fin n → Fin d → ℂ, (∀ i, IsUnitVec (π i)) →
      0 ≤ (star (prodVec π) ⬝ᵥ (ρ *ᵥ prodVec π)).re ∧
      ((star (prodVec π) ⬝ᵥ (ρ *ᵥ prodVec π)).re) ^ k ≤ zk ρ k := by
    intro π hπ
    set z := star (prodVec π) ⬝ᵥ (ρ *ᵥ prodVec π) with hz
    have hz0 : 0 ≤ z := hρ.1.dotProduct_mulVec_nonneg _
    have hzre := Complex.nonneg_iff.1 hz0
    refine ⟨hzre.1, ?_⟩
    have hzk' : z ^ k = ((z.re ^ k : ℝ) : ℂ) := by
      have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzre.2.symm])
      rw [this]; push_cast; simp
    have key := quad_le_trace (qk (Fin n) d k) (ShadowTomography.UpperBound.tensorPow ρ k)
      (wv (prodVec π) k) qk_herm qk_idem (qk_fix π) (wv_norm _ k (prodVec_norm π hπ)) hR
    rw [quad_tp, hzk', Complex.ofReal_re] at key
    rw [hzk]; exact key
  have hd0 : 0 < d := by omega
  let π0 : Fin n → Fin d → ℂ := fun _ => Pi.single ⟨0, hd0⟩ 1
  have hπ0 : ∀ i, IsUnitVec (π0 i) := by
    intro i
    unfold IsUnitVec
    simp [π0, Pi.single_apply, apply_ite]
  set T := {r : ℝ | ∃ π : Fin n → Fin d → ℂ, (∀ i, IsUnitVec (π i)) ∧
    r = (star (prodVec π) ⬝ᵥ (ρ *ᵥ prodVec π)).re} with hT
  have hfprod : fprod ρ = sSup T := rfl
  have hne : T.Nonempty := ⟨_, π0, hπ0, rfl⟩
  have hk0 : k ≠ 0 := by omega
  have hZ0 : 0 ≤ zk ρ k := by
    obtain ⟨h0, h1⟩ := hbound π0 hπ0
    exact le_trans (pow_nonneg h0 k) h1
  have hub : ∀ r ∈ T, r ≤ (zk ρ k) ^ ((k : ℝ)⁻¹) := by
    rintro r ⟨π, hπ, rfl⟩
    obtain ⟨h0, h1⟩ := hbound π hπ
    calc _ = (((star (prodVec π) ⬝ᵥ (ρ *ᵥ prodVec π)).re) ^ k) ^ ((k : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast h0 hk0).symm
      _ ≤ (zk ρ k) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg h0 k) h1 (by positivity)
  have hsup_le : sSup T ≤ (zk ρ k) ^ ((k : ℝ)⁻¹) := csSup_le hne hub
  have hsup0 : 0 ≤ sSup T := by
    obtain ⟨h0, -⟩ := hbound π0 hπ0
    exact le_trans h0 (le_csSup ⟨_, hub⟩ ⟨π0, hπ0, rfl⟩)
  rw [hfprod]
  calc (sSup T) ^ k ≤ ((zk ρ k) ^ ((k : ℝ)⁻¹)) ^ k := pow_le_pow_left₀ hsup0 hsup_le k
    _ = zk ρ k := Real.rpow_inv_natCast_pow hZ0 hk0
