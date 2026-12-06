-- Prove2me | Definitions.hex_e8.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VAddNonnegOfInt
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VAddNonnegOfInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:16:07.477062+00:00
-- url     : https://prove2.me/theorems/e8fbff6c-80d7-5ad6-8d3e-fc23a962a3cc
-- title:
--   VAdd Nonneg Of Int
-- statement:
--   Definitions and structural lemmas for VAdd Nonneg Of Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/VAddNonnegOfInt.lean

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_22.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassPairingIntegralFormRowIsIntegralStatement
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PerDecAtRef
end GlobalTheory.PerDecAtRef


