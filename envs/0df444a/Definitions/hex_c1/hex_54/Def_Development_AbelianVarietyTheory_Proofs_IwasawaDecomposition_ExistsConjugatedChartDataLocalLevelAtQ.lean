-- Prove2me | Definitions.hex_c1.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugatedChartDataLocalLevelAtQ
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugatedChartDataLocalLevelAtQ
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:23:53.844097+00:00
-- url     : https://prove2.me/theorems/c15471a3-75f5-5e22-a584-0880e364a7c7
-- title:
--   Exists Conjugated Chart Data Local Level At Q
-- statement:
--   Definitions and structural lemmas for Exists Conjugated Chart Data Local Level At Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugatedChartDataLocalLevelAtQ.lean

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_90.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepLevelConjBaseLatticeUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.ChEx
end GlobalTheory.Mem.Col2.ChEx


