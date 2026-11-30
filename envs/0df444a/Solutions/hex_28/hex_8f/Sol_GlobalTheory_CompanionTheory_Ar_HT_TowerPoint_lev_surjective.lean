-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.TowerPoint.lev_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:58:05.786152+00:00
-- url     : https://prove2.me/submissions/3bbc8d61-eab5-4ba3-8dd7-91c504756a78

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_9c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteIntegersPropertiesStatement
import Definitions.hex_76.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedLatticeTowerExistsStatement
import Definitions.hex_00.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupFromTowerStatement
import Definitions.hex_34.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerCompatibilityStatement
import Definitions.hex_ea.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerDualStatement
import Definitions.hex_31.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerFreeStatement
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_67.hex_f7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisRest
import Definitions.hex_30.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedDivisibleGroupExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.TowerPoint
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
omit [Fact p.Prime]
namespace GlobalTheory.CompanionTheory.Ar.HT.TowerPoint
theorem _root_.solution {La : Type} [AddCommGroup La] (n : ℕ) : Function.Surjective (lev (La := La) p n) :=
  fun t => by
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (Multiplicative.toAdd t)
    exact ⟨a, ha⟩
end GlobalTheory.CompanionTheory.Ar.HT.TowerPoint
