-- Prove2me | solution 1 for AccessibleMaps.eq_16
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:15.802293+00:00
-- url     : https://prove2.me/submissions/b4c92869-05f1-4707-bed2-3134926a6287

import Mathlib
import Definitions.hex_2c.hex_39.Def_AccessibleMaps_accessibleMap
import Definitions.hex_ed.hex_03.Def_AccessibleMaps_dilationMap
import Definitions.hex_9f.hex_62.Def_AccessibleMaps_inhomogeneousPart

open AccessibleMaps QAlgorithms.Papers.Independent.Next46.P02
open scoped InnerProduct

section

variable {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

omit [CompleteSpace K] in
private lemma parseval_sq {I : Type*} (b : HilbertBasis I ℂ K) (x : K) :
    HasSum (fun i => ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  simpa [HilbertBasis.repr_apply_apply] using
    (lp.hasSum_norm (p := 2) (by norm_num) (b.repr x))

-- Square summability passes to the adjoint by reversing the two basis indices.
private lemma sq_sum_adjoint (A : K →L[ℂ] L)
    (h : Summable fun i : basisIndex ℂ K => ‖A (referenceBasis i)‖ ^ 2) :
    Summable fun j : basisIndex ℂ L => ‖(A†) (referenceBasis j)‖ ^ 2 := by
  let f (p : basisIndex ℂ K × basisIndex ℂ L) :=
    ‖inner ℂ (referenceBasis p.2) (A (referenceBasis p.1))‖ ^ 2
  have hf : Summable f := by
    refine (summable_prod_of_nonneg (fun p => sq_nonneg _)).2 ⟨?_, ?_⟩
    · intro i
      exact (parseval_sq referenceBasis (A (referenceBasis i))).summable
    · exact h.congr fun i => (parseval_sq referenceBasis (A (referenceBasis i))).tsum_eq.symm
  refine hf.prod_symm.prod.congr fun j => ?_
  refine HasSum.tsum_eq ((parseval_sq referenceBasis ((A†) (referenceBasis j))).congr_fun ?_)
  intro i
  simp only [f, Prod.swap_prod_mk, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm
    (referenceBasis j) (A (referenceBasis i))]

private lemma sq_sum_comp (A : K →L[ℂ] K)
    (h : Summable fun i : basisIndex ℂ K => ‖A (referenceBasis i)‖ ^ 2) (B : L →L[ℂ] K) :
    Summable fun j : basisIndex ℂ L => ‖A (B (referenceBasis j))‖ ^ 2 := by
  have hs := (sq_sum_adjoint A h).mul_left (‖B†‖ ^ 2)
  have hb : Summable fun i : basisIndex ℂ K => ‖(B† ∘L A†) (referenceBasis i)‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) hs
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((B†).le_opNorm _) _
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply] using sq_sum_adjoint _ hb

-- A density operator has a summable diagonal even after bounded maps on both sides.
private lemma density_diag {D : K →L[ℂ] K} (hd : HayashiHoeffding.IsDensityOp D)
    (P : K →L[ℂ] L) (Q : L →L[ℂ] K) :
    Summable fun i : basisIndex ℂ L =>
      inner ℂ (referenceBasis i) (P (D (Q (referenceBasis i)))) := by
  have ht : Summable (basisDiagonal referenceBasis D) := by
    by_contra hn
    exact one_ne_zero (hd.2.2.symm.trans (tsum_eq_zero_of_not_summable hn))
  obtain ⟨A, hA⟩ : ∃ A : K →L[ℂ] K, D = A† ∘L A :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hd.1
  have hs : Summable fun i : basisIndex ℂ K => ‖A (referenceBasis i)‖ ^ 2 := by
    refine (Complex.reCLM.summable ht).congr fun i => ?_
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right, ← hA]
    rfl
  rw [hA]
  refine ((sq_sum_comp A hs (P†)).add (sq_sum_comp A hs Q)).of_norm_bounded (fun i => ?_)
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  have bound (x y : ℝ) : x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  exact (norm_inner_le_norm _ _).trans (bound _ _)

end

variable {a H : Type*} [Fintype a] [DecidableEq a] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

private lemma product_diag (E : AffineAssignment a H) (ρ : Matrix a a ℂ) (hρ : ρ ∈ E.V)
    (P : Composite a H →L[ℂ] H) (Q : H →L[ℂ] Composite a H) :
    Summable fun i : basisIndex ℂ H =>
      inner ℂ (referenceBasis i) (P (tensorOp ρ (E.marginal ρ) (Q (referenceBasis i)))) := by
  simp only [tensorOp, AffineAssignment.marginal, trA, block, sum_apply,
    ContinuousLinearMap.comp_apply, smul_apply, map_sum, Finset.smul_sum,
    map_smul, inner_sum, inner_smul_right]
  refine summable_sum fun j _ => summable_sum fun k _ => summable_sum fun l _ => ?_
  let proj := PiLp.proj 2 (fun _ : a => H) (𝕜 := ℂ)
  exact (density_diag (E.isDensityOp ρ hρ) (P ∘L inject j ∘L proj l)
    (inject l ∘L proj k ∘L Q)).mul_left (ρ j k)

theorem solution (E : AffineAssignment a H) (U : unitary (Composite a H →L[ℂ] Composite a H))
    (hω : ∀ ρ ∈ E.V, ∀ ρ' ∈ E.V, E.marginal ρ = E.marginal ρ')
    (hC : ∀ ρ ∈ E.V, ∀ ρ' ∈ E.V, E.correlation ρ = E.correlation ρ')
    (ρ₁ : Matrix a a ℂ) (hρ₁ : ρ₁ ∈ E.V) (ρ : Matrix a a ℂ) (hρ : ρ ∈ E.V) :
    accessibleMap E U ρ = dilationMap E U ρ₁ ρ + inhomogeneousPart E U ρ₁ := by
  unfold accessibleMap dilationMap inhomogeneousPart
  rw [hω ρ₁ hρ₁ ρ hρ, hC ρ₁ hρ₁ ρ hρ, AffineAssignment.correlation, ← sub_eq_iff_eq_add']
  ext i j
  let V : Composite a H →L[ℂ] Composite a H := U
  let P := PiLp.proj 2 (fun _ : a => H) i ∘L V
  let Q := V† ∘L inject j
  simp only [Matrix.sub_apply, reducedEvolution, trB, Matrix.of_apply, basisOperatorTrace,
    basisDiagonal, block, ContinuousLinearMap.comp_apply, sub_apply,
    map_sub, inner_sub_right]
  exact ((density_diag (E.isDensityOp ρ hρ) P Q).tsum_sub (product_diag E ρ hρ P Q)).symm
