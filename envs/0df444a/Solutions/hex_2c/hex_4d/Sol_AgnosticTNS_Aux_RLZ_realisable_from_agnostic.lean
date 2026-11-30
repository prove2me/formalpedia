-- Prove2me | solution 1 for AgnosticTNS.Aux.RLZ.realisable_from_agnostic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:07:13.366242+00:00
-- url     : https://prove2.me/submissions/504b7181-05de-40b3-9170-2d19eb977be1

import Mathlib
import Definitions.hex_85.hex_27.Def_AgnosticTNS_OPT
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
open Matrix
open scoped ComplexOrder MatrixOrder

namespace AgnosticTNS.Aux.RLZpf

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def NN (v : ι → ℂ) : ℝ := ∑ x, ‖v x‖ ^ 2

lemma expVal_mulVec (X A : Matrix ι ι ℂ) (v : ι → ℂ) :
    expVal X (A *ᵥ v) = expVal (Aᴴ * X * A) v := by
  unfold expVal
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma NN_eq (v : ι → ℂ) : NN v = expVal 1 v := by
  unfold NN expVal
  rw [Matrix.one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  norm_cast

lemma NN_nonneg (v : ι → ℂ) : 0 ≤ NN v := Finset.sum_nonneg fun _ _ => by positivity

lemma expVal_add (X Y : Matrix ι ι ℂ) (v : ι → ℂ) : expVal (X + Y) v = expVal X v + expVal Y v := by
  unfold expVal; rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma expVal_sub (X Y : Matrix ι ι ℂ) (v : ι → ℂ) : expVal (X - Y) v = expVal X v - expVal Y v := by
  unfold expVal; rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma expVal_diag (f : ι → ℝ) (w : ι → ℂ) :
    expVal (Matrix.diagonal fun i => (f i : ℂ)) w = ∑ i, f i * ‖w i‖ ^ 2 := by
  unfold expVal
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul']
  norm_cast

lemma herm_quad (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (v : ι → ℂ) :
    expVal X v = ∑ i, hX.eigenvalues i *
      ‖(star (hX.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2 ∧
    NN (star (hX.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) = NN v := by
  set U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : X = U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hX.spectral_theorem]
    rfl
  have h1 : U * star U = 1 := Unitary.coe_mul_star_self _
  constructor
  · rw [← expVal_diag, expVal_mulVec, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose,
      ← Matrix.star_eq_conjTranspose, ← hspec]
  · rw [NN_eq, NN_eq, expVal_mulVec, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose,
      Matrix.mul_one, ← Matrix.star_eq_conjTranspose, h1]

lemma psd_quad_le (Y : Matrix ι ι ℂ) (hY : Y.PosSemidef) (v : ι → ℂ) :
    expVal Y v ≤ NN v * Y.trace.re := by
  obtain ⟨h1, h2⟩ := herm_quad Y hY.1 v
  have htr : Y.trace.re = ∑ i, hY.1.eigenvalues i := by
    rw [hY.1.trace_eq_sum_eigenvalues]; simp
  rw [h1, ← h2, htr, mul_comm, NN, Finset.sum_mul_sum]
  apply Finset.sum_le_sum; intro i _
  have hle : ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2 ≤
      ∑ j, ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  calc hY.1.eigenvalues i * ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2
      ≤ hY.1.eigenvalues i * ∑ j, ‖(star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle (hY.eigenvalues_nonneg i)
    _ = _ := by rw [Finset.mul_sum]

lemma traceNorm_eq (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i, |hX.eigenvalues i| := by
  set U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : X = U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hX.spectral_theorem]
    rfl
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have conj_mul : ∀ d e : ι → ℂ, (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal (fun i => d i * e i) * star U := by
    intro d e
    have : U * Matrix.diagonal d * star U * (U * Matrix.diagonal e * star U) =
        U * Matrix.diagonal d * (star U * U) * Matrix.diagonal e * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]
  have trace_conj : ∀ d : ι → ℂ, Matrix.trace (U * Matrix.diagonal d * star U) = ∑ i, d i := by
    intro d; rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
  set B : Matrix ι ι ℂ := U * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * star U
  have hB : 0 ≤ B := by
    rw [Matrix.nonneg_iff_posSemidef]
    have := (Matrix.PosSemidef.diagonal (R := ℂ) (n := ι)
      (d := fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) (fun i => by
        simp only [Pi.zero_apply]; exact_mod_cast abs_nonneg _)).mul_mul_conjTranspose_same U
    simpa [B, Matrix.star_eq_conjTranspose] using this
  have hBB : B * B = Xᴴ * X := by
    have e1 : Xᴴ * X = (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) *
        (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) := by
      rw [hX.eq, ← hspec]
    rw [e1, conj_mul, conj_mul]
    have : (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ) * ((|hX.eigenvalues i| : ℝ) : ℂ)) =
        fun i => ((hX.eigenvalues i : ℝ) : ℂ) * ((hX.eigenvalues i : ℝ) : ℂ) := by
      funext i; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
    rw [this]
  unfold WildeQIT.traceNorm
  rw [CFC.sqrt_unique hBB hB, trace_conj]
  simp [Complex.ofReal_re]

lemma herm_abs_le (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (v : ι → ℂ) :
    |expVal A v| ≤ WildeQIT.traceNorm A * NN v := by
  obtain ⟨h1, h2⟩ := herm_quad A hA v
  rw [h1, traceNorm_eq A hA, ← h2, NN, Finset.sum_mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_two_nonneg ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖)]
  have hle : ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2 ≤
      ∑ j, ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  calc |hA.eigenvalues i| * ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2
      ≤ |hA.eigenvalues i| * ∑ j, ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

end AgnosticTNS.Aux.RLZpf


open Matrix
open scoped ComplexOrder MatrixOrder

namespace AgnosticTNS.Aux.RLZpf2
open AgnosticTNS.Aux.RLZpf

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma dot_self (u : ι → ℂ) : star u ⬝ᵥ u = ((NN u : ℝ) : ℂ) := by
  simp only [NN, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

lemma vmv_mul (a b c e : ι → ℂ) :
    vecMulVec a (star b) * vecMulVec c (star e) = (star b ⬝ᵥ c) • vecMulVec a (star e) := by
  ext x y
  simp only [mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma spec (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hX.spectral_theorem]
  rfl

lemma conj_mul' (U : Matrix ι ι ℂ) (hU : star U * U = 1) (d e : ι → ℂ) :
    (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal (fun i => d i * e i) * star U := by
  have : U * Matrix.diagonal d * star U * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal d * (star U * U) * Matrix.diagonal e * star U := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]

lemma trace_conj' (U : Matrix ι ι ℂ) (hU : star U * U = 1) (d : ι → ℂ) :
    Matrix.trace (U * Matrix.diagonal d * star U) = ∑ i, d i := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

lemma sq_eigs (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    (X * X).trace.re = ∑ i, (hX.eigenvalues i) ^ 2 := by
  have hU : star (hX.eigenvectorUnitary : Matrix ι ι ℂ) * (hX.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  have e : X * X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ) * ((hX.eigenvalues i : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix ι ι ℂ) := by
    conv_lhs => rw [spec X hX]
    exact conj_mul' _ hU _ _
  rw [e, trace_conj' _ hU]
  simp [pow_two, ← Complex.ofReal_mul]

lemma rank_le_two (u v : ι → ℂ) :
    (vecMulVec u (star u) - vecMulVec v (star v)).rank ≤ 2 := by
  unfold Matrix.rank
  have hle : LinearMap.range (vecMulVec u (star u) - vecMulVec v (star v)).mulVecLin ≤
      Submodule.span ℂ (Set.range ![u, v]) := by
    rintro y ⟨x, rfl⟩
    have : (vecMulVec u (star u) - vecMulVec v (star v)).mulVecLin x =
        (star u ⬝ᵥ x) • u - (star v ⬝ᵥ x) • v := by
      rw [mulVecLin_apply]
      funext k
      rw [sub_mulVec]
      simp only [Pi.sub_apply, mulVec, dotProduct, vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul, Pi.star_apply, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  calc Module.finrank ℂ (LinearMap.range (vecMulVec u (star u) - vecMulVec v (star v)).mulVecLin)
      ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range ![u, v])) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin 2) := finrank_range_le_card _
    _ = 2 := by simp

lemma trace_sq (u v : ι → ℂ) (hu : NN u = 1) (hv : NN v = 1) :
    ((vecMulVec u (star u) - vecMulVec v (star v)) * (vecMulVec u (star u) - vecMulVec v (star v))).trace.re
      = 2 - 2 * ‖star u ⬝ᵥ v‖ ^ 2 := by
  rw [sub_mul, mul_sub, mul_sub, vmv_mul, vmv_mul, vmv_mul, vmv_mul]
  simp only [trace_sub, trace_smul, trace_vecMulVec, smul_eq_mul, Complex.sub_re]
  rw [dot_self, dot_self, hu, hv]
  have h1 : u ⬝ᵥ star v = star (star u ⬝ᵥ v) := by
    rw [star_dotProduct, star_star, dotProduct_comm]
  have h2 : v ⬝ᵥ star u = star u ⬝ᵥ v := by rw [dotProduct_comm]
  have h3 : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := star_dotProduct _ _
  rw [h1, h2, h3, dotProduct_comm u (star u), dot_self, hu, dotProduct_comm v (star v), dot_self, hv]
  have : (star (star u ⬝ᵥ v) * (star u ⬝ᵥ v)).re = ‖star u ⬝ᵥ v‖ ^ 2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    norm_cast
  have h4 : ((star u ⬝ᵥ v) * star (star u ⬝ᵥ v)).re = ‖star u ⬝ᵥ v‖ ^ 2 := by
    rw [mul_comm]; exact this
  simp only [Complex.ofReal_one, one_mul, Complex.one_re]
  rw [this, h4]; ring

theorem pure_bound (u v : ι → ℂ) (hu : NN u = 1) (hv : NN v = 1) :
    WildeQIT.traceNorm (vecMulVec u (star u) - vecMulVec v (star v)) ≤
      2 * Real.sqrt (1 - ‖star u ⬝ᵥ v‖ ^ 2) := by
  set A := vecMulVec u (star u) - vecMulVec v (star v) with hA
  have hH : A.IsHermitian := by
    rw [hA]; unfold IsHermitian
    rw [conjTranspose_sub, conjTranspose_vecMulVec, conjTranspose_vecMulVec, star_star, star_star]
  rw [traceNorm_eq A hH]
  have hrank := rank_le_two u v
  rw [← hA, hH.rank_eq_card_non_zero_eigs] at hrank
  have hsq : ∑ i, hH.eigenvalues i ^ 2 = 2 - 2 * ‖star u ⬝ᵥ v‖ ^ 2 := by
    rw [← sq_eigs A hH]; exact trace_sq u v hu hv
  set f : ι → ℝ := fun i => if hH.eigenvalues i ≠ 0 then 1 else 0 with hf
  have hsum : ∑ i, |hH.eigenvalues i| = ∑ i, f i * |hH.eigenvalues i| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : hH.eigenvalues i = 0
    · simp [hf, h]
    · simp [hf, h]
  have hf2 : ∑ i, f i ^ 2 ≤ 2 := by
    have : ∑ i, f i ^ 2 = (Fintype.card {i // hH.eigenvalues i ≠ 0} : ℝ) := by
      rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
      push_cast
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : hH.eigenvalues i = 0 <;> simp [hf, h]
    rw [this]; exact_mod_cast hrank
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun i => |hH.eigenvalues i|)
  simp only [sq_abs] at hCS
  rw [← hsum, hsq] at hCS
  have hnn : 0 ≤ ∑ i, |hH.eigenvalues i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 ≤ 2 - 2 * ‖star u ⬝ᵥ v‖ ^ 2 := by
    rw [← hsq]; exact Finset.sum_nonneg fun i _ => sq_nonneg (hH.eigenvalues i)
  have key : (∑ i, |hH.eigenvalues i|) ^ 2 ≤ (2 * Real.sqrt (1 - ‖star u ⬝ᵥ v‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  exact (pow_le_pow_iff_left₀ hnn (by positivity) (by norm_num : (2:ℕ) ≠ 0)).1 key

end AgnosticTNS.Aux.RLZpf2

namespace AgnosticTNS.Aux.RLZpf3
open AgnosticTNS AgnosticTNS.Aux.RLZpf AgnosticTNS.Aux.RLZpf2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma expVal_vmv (a x : ι → ℂ) : expVal (vecMulVec a (star a)) x = ‖star a ⬝ᵥ x‖ ^ 2 := by
  unfold expVal
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    star_dotProduct x a, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma cs (a x : ι → ℂ) : ‖star a ⬝ᵥ x‖ ^ 2 ≤ NN a * NN x := by
  have h1 : ‖star a ⬝ᵥ x‖ ≤ ∑ i, ‖a i‖ * ‖x i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, Pi.star_apply, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖x i‖)
  calc ‖star a ⬝ᵥ x‖ ^ 2 ≤ (∑ i, ‖a i‖ * ‖x i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ NN a * NN x := by unfold NN; exact h2

lemma norm_dot_comm (a x : ι → ℂ) : ‖star a ⬝ᵥ x‖ = ‖star x ⬝ᵥ a‖ := by
  rw [← norm_star (star a ⬝ᵥ x), star_dotProduct, star_star]

lemma unit_of_mem {n d χ : ℕ} {G : SimpleGraph (Fin n)} {φ : (Fin n → Fin d) → ℂ}
    (h : φ ∈ TNSchi d G χ) : NN φ = 1 := by
  simp only [TNSchi, Set.mem_iUnion] at h
  obtain ⟨_, _, h⟩ := h
  exact h.2

end AgnosticTNS.Aux.RLZpf3

open AgnosticTNS AgnosticTNS.Aux.RLZpf AgnosticTNS.Aux.RLZpf2 AgnosticTNS.Aux.RLZpf3 in
theorem solution {n d χ : ℕ} (G : SimpleGraph (Fin n)) (ψ : (Fin n → Fin d) → ℂ)
    (hψ : ψ ∈ TNSchi d G χ) (ψhat : (Fin n → Fin d) → ℂ) (hψhat : ∑ x, ‖ψhat x‖ ^ 2 = 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hov : OPT d G χ (vecMulVec ψ (star ψ)) - ε ^ 2 / 4 ≤ expVal (vecMulVec ψ (star ψ)) ψhat) :
    OPT d G χ (vecMulVec ψ (star ψ)) = 1 ∧
      WildeQIT.traceNorm (vecMulVec ψhat (star ψhat) - vecMulVec ψ (star ψ)) ≤ ε := by
  have hN : NN ψ = 1 := unit_of_mem hψ
  have hNh : NN ψhat = 1 := hψhat
  have hOPT : OPT d G χ (vecMulVec ψ (star ψ)) = 1 := by
    unfold OPT
    apply IsGreatest.csSup_eq
    refine ⟨⟨ψ, hψ, ?_⟩, ?_⟩
    · rw [expVal_vmv, dot_self, hN]; simp
    · rintro _ ⟨φ, hφ, rfl⟩
      rw [expVal_vmv]
      have := cs ψ φ
      rw [hN, unit_of_mem hφ, one_mul] at this
      exact this
  refine ⟨hOPT, ?_⟩
  rw [hOPT, expVal_vmv] at hov
  refine (pure_bound ψhat ψ hNh hN).trans ?_
  rw [norm_dot_comm]
  have h1 : 1 - ‖star ψ ⬝ᵥ ψhat‖ ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
  have h2 : Real.sqrt (1 - ‖star ψ ⬝ᵥ ψhat‖ ^ 2) ≤ ε / 2 := by
    calc Real.sqrt (1 - ‖star ψ ⬝ᵥ ψhat‖ ^ 2) ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = ε / 2 := Real.sqrt_sq (by linarith)
  linarith
