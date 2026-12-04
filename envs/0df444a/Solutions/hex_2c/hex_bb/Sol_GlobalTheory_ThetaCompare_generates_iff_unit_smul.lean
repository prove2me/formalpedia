-- Prove2me | solution 1 for GlobalTheory.ThetaCompare.generates_iff_unit_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:33:52.769923+00:00
-- url     : https://prove2.me/submissions/5b11ae14-82b4-4051-8752-08742c969fd3

import Mathlib
import Definitions.hex_51.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGen
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_be.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSectionsClosedFibre
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_38.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsPrincipalIdealRingOfIsLocalization
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfUniformisationOverDvr
import Definitions.hex_4c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitMulClauseOfGeneratesIffNonzero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaCompare
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.IndefiniteRowSideFullHecke.ThetaSectionsClosedFibre
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
namespace GlobalTheory.ThetaCompare
theorem _root_.solution [IsLocalRing R] {t : M} (ht : ∀ s, ∃ a : R, s = a • t) (g : M) :
    (∀ s, ∃ a : R, s = a • g) ↔ ∃ u : Rˣ, g = (u : R) • t := by
  constructor
  · intro hg
    obtain ⟨a, ha⟩ := ht g
    obtain ⟨c, hc⟩ := hg t
    rcases isUnit_or_isUnit_one_sub_self (c * a) with h | h
    · obtain ⟨u, rfl⟩ := isUnit_of_mul_isUnit_right h
      exact ⟨u, ha⟩
    · have h₀ : t = 0 := by
        refine (h.smul_eq_zero).1 ?_
        rw [sub_smul, one_smul, mul_smul, ← ha, ← hc, sub_self]
      exact ⟨1, by rw [ha, h₀, smul_zero, smul_zero]⟩
  · rintro ⟨u, rfl⟩ s
    obtain ⟨a, ha⟩ := ht s
    exact ⟨a * u⁻¹.val, by rw [smul_smul, Units.inv_mul_cancel_right]; exact ha⟩
end GlobalTheory.ThetaCompare
