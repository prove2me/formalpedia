-- Prove2me | solution 1 for PI.SelfDualHermitianLattices.Hd.locE_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:32:36.643451+00:00
-- url     : https://prove2.me/submissions/065c6ed8-d86b-48c1-a2c1-b855a3dc3b8f

import Definitions.hex_c4.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_IsSelfDual
import Definitions.hex_0d.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_LocEExistsDelta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
set_option linter.style.haveILetI false
open ValuativeRel
open PI PI.SelfDualHermitianLattices PI.SelfDualHermitianLattices.Hd
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace PI.SelfDualHermitianLattices.Hd
theorem _root_.solution (L : LocE F E) [CharZero F] {δ : E} (hcj : L.cj δ = -δ) {d : F} (hd0 : d ≠ 0)
    (hd : δ * δ = algebraMap F E d) (x : E) :
    ∃ a b : F, x = algebraMap F E a + algebraMap F E b * δ := by
  have h1 : L.cj (x + L.cj x) = x + L.cj x := by rw [map_add, L.cj_cj, add_comm]
  obtain ⟨A, hA⟩ := (L.cj_fix _).mp h1
  have h2 : L.cj ((x - L.cj x) * δ) = (x - L.cj x) * δ := by
    rw [map_mul, map_sub, L.cj_cj, hcj]; ring
  obtain ⟨Bc, hB⟩ := (L.cj_fix _).mp h2
  refine ⟨A / 2, Bc / (2 * d), ?_⟩
  have h2ne : (2 : F) ≠ 0 := two_ne_zero
  have hu : IsUnit (algebraMap F E (2 * d)) := (IsUnit.mk0 _ (mul_ne_zero h2ne hd0)).map _
  apply hu.mul_left_cancel
  rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul]
  have e1 : 2 * d * (A / 2) = d * A := by field_simp
  have e2 : 2 * d * (Bc / (2 * d)) = Bc := by field_simp
  rw [e1, e2, map_mul, map_mul, hA, hB, map_ofNat]
  linear_combination (-(x - L.cj x)) * hd
end PI.SelfDualHermitianLattices.Hd
