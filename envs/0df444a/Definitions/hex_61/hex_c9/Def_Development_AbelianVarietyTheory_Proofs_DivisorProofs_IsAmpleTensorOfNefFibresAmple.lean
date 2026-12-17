-- Prove2me | Definitions.hex_61.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleTensorOfNefFibresAmple
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleTensorOfNefFibresAmple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:04:03.197752+00:00
-- url     : https://prove2.me/theorems/61c9991d-b796-505b-a9c6-4cecfe6f5d19
-- title:
--   Is Ample Tensor Of Nef Fibres Ample
-- statement:
--   Definitions and structural lemmas for Is Ample Tensor Of Nef Fibres Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAmpleTensorOfNefFibresAmple.lean

import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_6b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleTensorNefAmpleFiniteFieldFibreStatement
import Definitions.hex_db.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RelAmpleNearFibreFlatProjective
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_ea.hex_18.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SecondChernDegreeVanishesTrueSurfaces
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_1c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAmpleLBOfFibres
import Definitions.hex_33.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyGenericFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
open Limits
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AmpleNefFibZ
end GlobalTheory.AmpleNefFibZ


