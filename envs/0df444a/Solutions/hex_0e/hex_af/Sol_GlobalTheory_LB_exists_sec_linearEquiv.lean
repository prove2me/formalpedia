-- Prove2me | solution 1 for GlobalTheory.LB.exists_sec_linearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:39:50.79101+00:00
-- url     : https://prove2.me/submissions/82523890-f235-4ff1-80ae-bed609671568

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_7a.hex_25.Thm_GlobalTheory_LB_exists_toMod_iso_tilde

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.LB
variable {X : Scheme.{0}}
variable {R : Type} [CommRing R] {L M : LB (Sp R)}
variable (R)
namespace GlobalTheory.LB
theorem _root_.solution (N : Type*) [AddCommGroup N] [Module R N] [Module.Invertible R N] :
    ∃ L : LB (Sp R), L.IsLB ∧ Nonempty (LB.Sec L ≃ₗ[R] N) := by
  obtain ⟨L, hL, ⟨φ⟩⟩ := exists_toMod_iso_tilde (S := CommRingCat.of R)
    (ModuleCat.of R (CommRing.Pic.mk R N))
  have ψ := (tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).preimageIso
    (X := ModuleCat.of R (LB.Sec L)) (Y := ModuleCat.of R (CommRing.Pic.mk R N))
    (tildeSecIso hL ≪≫ φ)
  exact ⟨L, hL, ⟨ψ.toLinearEquiv ≪≫ₗ CommRing.Pic.mk.linearEquiv R N⟩⟩
end GlobalTheory.LB
