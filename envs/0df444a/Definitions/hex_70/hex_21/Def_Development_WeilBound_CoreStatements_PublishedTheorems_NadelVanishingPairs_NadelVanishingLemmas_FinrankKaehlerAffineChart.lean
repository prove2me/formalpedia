-- Prove2me | Definitions.hex_70.hex_21.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_FinrankKaehlerAffineChart
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_FinrankKaehlerAffineChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:51:52.056493+00:00
-- url     : https://prove2.me/theorems/702120d1-c5ed-5b60-9b7b-ed29b70f6c64
-- title:
--   Finrank Kaehler Affine Chart
-- statement:
--   Definitions and structural lemmas for Finrank Kaehler Affine Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/FinrankKaehlerAffineChart.lean

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f6.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameDiv
import Definitions.hex_13.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtaleCoordinatesOnOpenRestrictAffineOpenStatement
import Definitions.hex_6a.hex_b6.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_EtaleCoordinatesKaehlerBasis
import Definitions.hex_90.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendLinearIndependentDifferentialsStatement
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.LogPair
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LogPair.ChartPt
end GlobalTheory.LogPair.ChartPt
noncomputable section
namespace GlobalTheory.LogPair.ChartPt
end GlobalTheory.LogPair.ChartPt


