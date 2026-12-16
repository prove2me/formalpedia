-- Prove2me | Definitions.hex_c9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharacterAllChartsFurtherPlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharacterAllChartsFurtherPlacesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:25:49.025118+00:00
-- url     : https://prove2.me/theorems/c983e86e-989e-5efd-b3bc-4c11c7b52895
-- title:
--   Exists Character All Charts Further Places Statement
-- statement:
--   Definitions and structural lemmas for Exists Character All Charts Further Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCharacterAllChartsFurtherPlacesStatement.lean

import Mathlib
import Definitions.hex_19.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharacterAllChartsFurtherPlaces
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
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


