-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P43.transpose_not_cp
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:30:32.817648+00:00
-- url     : https://prove2.me/submissions/9b4762bd-37b0-4634-90bc-0f171a7070c1

import Definitions.hex_26.hex_9d.Def_QAlgorithms_Papers_Independent_Intakethird100_P43

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder
open QAlgorithms.Papers.Independent.Intakethird100.P43
open QAlgorithms.Papers.Independent.Information100.P04
  (gamma copies bellProjector negativeProjector werner)
open QAlgorithms.Papers.Independent.Information100.P30 (IsPositiveMap)

attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution (d : ℕ) (hd : 2 ≤ d) :
    IsPPTMap ((Matrix.transposeLinearEquiv (Fin d × Fin d) (Fin d × Fin d) ℂ ℂ).toLinearMap) ∧
      ¬ QAlgorithms.Entanglement.IsCompletelyPositive ((Matrix.transposeLinearEquiv (Fin d × Fin d) (Fin d × Fin d) ℂ ℂ).toLinearMap) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro X hX
      exact hX.transpose
    · intro X
      simp [Matrix.trace_transpose]
    · intro X hX
      have : gamma ((Matrix.transposeLinearEquiv (Fin d × Fin d) (Fin d × Fin d) ℂ ℂ).toLinearMap (gamma X)) = Xᵀ := by
        ext i j
        rfl
      rw [this]
      exact hX.transpose
  · intro h
    have h0 : 0 < d := by omega
    have h1 : 1 < d := by omega
    let x0 : Fin d × Fin d := (⟨0, h0⟩, ⟨0, h0⟩)
    let x1 : Fin d × Fin d := (⟨0, h0⟩, ⟨1, h1⟩)
    have hne : x0 ≠ x1 := by
      intro e
      have := congrArg (fun p => (p.2 : ℕ)) e
      simp [x0, x1] at this
    let x : Fin 2 → Fin d × Fin d := ![x0, x1]
    let v : Fin 2 × (Fin d × Fin d) → ℂ := fun p => if p.2 = x p.1 then 1 else 0
    have hpsd := h 2 (Matrix.vecMulVec v (star v)) (Matrix.posSemidef_vecMulVec_self_star v)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    have key := hpsd.2 (Pi.single (0, x1) 1 - Pi.single (1, x0) 1)
    have hx : ∀ a b : Fin 2, ∀ i j, (Matrix.vecMulVec v (star v)) (a, i) (b, j) = (if i = x a then 1 else 0) * (if j = x b then 1 else 0) := by
      intro a b i j
      simp [Matrix.vecMulVec, v]
    simp only [QAlgorithms.idTensorSuperop] at key
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hx, Pi.single_apply, x, x0, x1, hne, hne.symm] at key
    simp [ite_and, Finset.sum_ite_eq] at key
    rw [Complex.le_def] at key
    norm_num at key

