-- Prove2me | Definitions.hex_db.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FurtherPlacesGroupContainsChartLevels
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FurtherPlacesGroupContainsChartLevels
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:21:10.929392+00:00
-- url     : https://prove2.me/theorems/db3800f1-1427-58c6-9ea8-05482b694957
-- title:
--   Further Places Group Contains Chart Levels
-- statement:
--   Definitions and structural lemmas for Further Places Group Contains Chart Levels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FurtherPlacesGroupContainsChartLevels.lean

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_61.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupLeBaseLatticeLevel
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupContainsPrincipalCongruence
import Definitions.hex_7e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupFiniteIndexAtFurtherPlaceStatement
import Definitions.hex_c9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharacterAllChartsFurtherPlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.TC
end GlobalTheory.Mem.Col2.TC
end


