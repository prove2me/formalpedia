-- Prove2me | solution 1 for ShorEBAdditivity.eq_21
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:40:07.814156+00:00
-- url     : https://prove2.me/submissions/723d9f6d-71e3-49c0-af44-521eae3c5b3b

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_17.hex_dd.Def_ShorEBAdditivity_tensorChannel
import Definitions.hex_42.hex_06.Def_ShorEBAdditivity_sigmaABC

open QAlgorithms ShorEBAdditivity
open scoped Kronecker

namespace ShorEq21Aux

lemma chan_expand {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ψ : Superop ι κ) (hΨ : IsChannel Ψ) (X : Matrix ι ι ℂ) :
    Ψ X = ∑ i, ∑ j, X i j • Ψ (Matrix.single i j 1) := by
  obtain ⟨m, E, -, hE⟩ := hΨ
  simp only [hE, krausApply]
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show Matrix.single k i (X k i) = X k i • Matrix.single k i (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]]
  rw [Matrix.mul_smul, Matrix.smul_mul]

end ShorEq21Aux

open ShorEq21Aux in
theorem solution {A A' B B' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    (Ψ : Superop A A') (Φ : Superop B B') (hΨ : IsChannel Ψ) (hΦ : IsChannel Φ)
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) {m : ℕ} (q : Fin m → ℝ)
    (a : Fin m → EuclideanSpace ℂ A) (b : Fin m → EuclideanSpace ℂ B')
    (hdec : idTensorSuperop Φ ρ = ∑ j, (q j : ℂ) • (pureDensity (a j) ⊗ₖ pureDensity (b j))) :
    traceRight (sigmaABC Ψ q a b) = ∑ j, (q j : ℂ) • (Ψ (pureDensity (a j)) ⊗ₖ pureDensity (b j)) ∧
      ∑ j, (q j : ℂ) • (Ψ (pureDensity (a j)) ⊗ₖ pureDensity (b j)) = tensorChannel Ψ Φ ρ := by
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [traceRight, sigmaABC, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  · -- key identity: tensorChannel = (Ψ ⊗ id) ∘ (id ⊗ Φ)
    have key : tensorChannel Ψ Φ ρ = Matrix.of fun x y => ∑ i, ∑ j,
        Ψ (Matrix.single i j 1) x.1 y.1 * idTensorSuperop Φ ρ (i, x.2) (j, y.2) := by
      ext x y
      simp only [tensorChannel, idTensorSuperop, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [chan_expand Φ hΦ]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [key, hdec]
    ext x y
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ => by rw [chan_expand Ψ hΨ (pureDensity (a j))]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
