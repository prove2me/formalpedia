-- Prove2me | Definitions.hex_17.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FurtherPlacePenultimateChartCharacterInverseValuStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FurtherPlacePenultimateChartCharacterInverseValuStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:53:59.761482+00:00
-- url     : https://prove2.me/theorems/175d499c-37a1-5a66-9e42-318417e5899d
-- title:
--   Further Place Penultimate Chart Character Inverse Valu Statement
-- statement:
--   Definitions and structural lemmas for Further Place Penultimate Chart Character Inverse Valu Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FurtherPlacePenultimateChartCharacterInverseValuStatement.lean

import Mathlib
import Definitions.hex_f5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FurtherPlacePenultimateChartCharacterInverseValu
import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_c6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NearPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


