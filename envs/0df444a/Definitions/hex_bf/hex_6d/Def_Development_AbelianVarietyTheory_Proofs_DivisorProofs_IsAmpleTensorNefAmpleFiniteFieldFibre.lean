-- Prove2me | Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleTensorNefAmpleFiniteFieldFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleTensorNefAmpleFiniteFieldFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:28:52.429721+00:00
-- url     : https://prove2.me/theorems/bf6d5c2b-25c6-5953-8e70-8557bf84e55f
-- title:
--   Is Ample Tensor Nef Ample Finite Field Fibre
-- statement:
--   Definitions and structural lemmas for Is Ample Tensor Nef Ample Finite Field Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAmpleTensorNefAmpleFiniteFieldFibre.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_62.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensOfIsNef
import Definitions.hex_01.hex_c6.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_NefLineBundleNumericalTheoremsProof
import Definitions.hex_1e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefIntersectionNumberNonnegSubscheme
import Definitions.hex_b8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveDegreeNonnegZmodFibreOfNefOnFiniteFieldFibr
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AmpleFibre
end GlobalTheory.AmpleFibre


