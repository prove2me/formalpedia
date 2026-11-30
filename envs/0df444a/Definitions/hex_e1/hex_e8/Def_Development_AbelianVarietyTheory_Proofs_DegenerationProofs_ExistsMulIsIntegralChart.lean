-- Prove2me | Definitions.hex_e1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulIsIntegralChart
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulIsIntegralChart
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:10:45.216302+00:00
-- url     : https://prove2.me/theorems/e1e88a06-af36-55c6-b555-dc0a81125bf0
-- title:
--   Exists Mul Is Integral Chart
-- statement:
--   Definitions and structural lemmas for Exists Mul Is Integral Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMulIsIntegralChart.lean

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_99.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveClosureIsProjOverStatement
import Definitions.hex_c9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsIntegralMulPowOfSubalgebra
import Definitions.hex_fb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsNmOfIsClVeronese
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
namespace GlobalTheory.ZH
end GlobalTheory.ZH


