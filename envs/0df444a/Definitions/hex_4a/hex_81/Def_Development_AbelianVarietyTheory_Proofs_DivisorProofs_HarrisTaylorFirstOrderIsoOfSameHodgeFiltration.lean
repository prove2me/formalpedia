-- Prove2me | Definitions.hex_4a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFirstOrderIsoOfSameHodgeFiltration
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFirstOrderIsoOfSameHodgeFiltration
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:41:58.694843+00:00
-- url     : https://prove2.me/theorems/4a81df56-8bd4-5940-958a-d8e7ecab5f21
-- title:
--   Harris Taylor First Order Iso Of Same Hodge Filtration
-- statement:
--   Definitions and structural lemmas for Harris Taylor First Order Iso Of Same Hodge Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorFirstOrderIsoOfSameHodgeFiltration.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumProjSingle
import Definitions.hex_37.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBCTrivSqZeroExt
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckDeformationOfLifting
import Definitions.hex_27.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructureStatement
import Definitions.hex_7d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeHomLiftingNilpotentDividedPowersStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_ee.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueTorsionLiftOfHenselian
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_9f.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualAbelianSchemeExistsBidualityStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftedHodgeFiltrationEqOfSameLiftsStatement
import Definitions.hex_33.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPolarisationBundlesCorrespondDeformaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
namespace GlobalTheory.HTFirstOrderIso
instance isArtinianRing_dualNumber (k : Type) [Field k] : IsArtinianRing (DualNumber k) := by
  haveI : Module.Finite k (DualNumber k) := inferInstanceAs (Module.Finite k (k × k))
  exact IsArtinianRing.of_finite k (DualNumber k)
end GlobalTheory.HTFirstOrderIso
namespace GlobalTheory.HTFirstOrderIso
end GlobalTheory.HTFirstOrderIso


