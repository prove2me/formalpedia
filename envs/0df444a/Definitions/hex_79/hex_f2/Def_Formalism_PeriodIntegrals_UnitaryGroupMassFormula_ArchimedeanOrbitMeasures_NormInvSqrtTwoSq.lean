-- Prove2me | Definitions.hex_79.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NormInvSqrtTwoSq
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NormInvSqrtTwoSq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T05:33:28.987052+00:00
-- url     : https://prove2.me/theorems/79f292d0-90ff-543a-b71b-11c48e755947
-- title:
--   Norm Inv Sqrt Two Sq
-- statement:
--   Definitions and structural lemmas for Norm Inv Sqrt Two Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/NormInvSqrtTwoSq.lean

import Mathlib
import Definitions.hex_66.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjCong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Matrix
def sgn {n : ℕ} (ε : Fin n → Bool) (i : Fin n) : ℂ := if ε i then 1 else -1
def cpx {k m : ℕ} (u : EuclideanSpace ℝ (Fin k × Fin m × Bool)) (a : Fin k) (b : Fin m) : ℂ :=
  ⟨u (a, b, true), u (a, b, false)⟩
theorem cpx_add {k m : ℕ} (u v : EuclideanSpace ℝ (Fin k × Fin m × Bool)) (a b) :
    cpx (u + v) a b = cpx u a b + cpx v a b := by
  apply Complex.ext <;> simp [cpx]
theorem cpx_smul {k m : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin k × Fin m × Bool)) (a b) :
    cpx (c • u) a b = (c : ℂ) * cpx u a b := by
  apply Complex.ext <;> simp [cpx]
def r2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
variable {n k m : ℕ} (ε : Fin n → Bool) (S : Finset (Fin n)) (eS : Fin k ≃ {i // i ∈ S})
  (eU : Fin m ≃ {i // i ∉ S}) {η : Type} [Fintype η] (H : EuclideanSpace ℝ η →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ)
def xiF (z : EuclideanSpace ℝ (Fin k × Fin m × Bool) × EuclideanSpace ℝ η) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j =>
    if hi : i ∈ S then (if hj : j ∈ S then 0 else r2 * cpx z.1 (eS.symm ⟨i, hi⟩) (eU.symm ⟨j, hj⟩))
    else (if hj : j ∈ S then -(sgn ε i * sgn ε j) * star (r2 * cpx z.1 (eS.symm ⟨j, hj⟩) (eU.symm ⟨i, hi⟩))
      else sgn ε i * Complex.I * H z.2 (eU.symm ⟨i, hi⟩) (eU.symm ⟨j, hj⟩))
def xiL : EuclideanSpace ℝ (Fin k × Fin m × Bool) × EuclideanSpace ℝ η →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun := xiF ε S eS eU H
  map_add' a b := by
    ext i j
    simp only [xiF, Matrix.add_apply]
    split_ifs <;> (try simp [cpx_add]) <;> ring
  map_smul' c z := by
    ext i j
    simp only [xiF, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> (try simp [cpx_smul, Complex.real_smul, Complex.conj_ofReal]) <;> ring
end PI.AprimeInfW


