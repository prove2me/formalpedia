-- Prove2me | Definitions.hex_9f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LastStepIntegralFormLocalCoordsMemIntegralSpan
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LastStepIntegralFormLocalCoordsMemIntegralSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:41:13.146177+00:00
-- url     : https://prove2.me/theorems/9f8cd17b-dfb1-517b-a636-f753717366ec
-- title:
--   Last Step Integral Form Local Coords Mem Integral Span
-- statement:
--   Definitions and structural lemmas for Last Step Integral Form Local Coords Mem Integral Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LastStepIntegralFormLocalCoordsMemIntegralSpan.lean

import Mathlib
import Definitions.hex_3a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoP
import Definitions.hex_01.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalBasisRepLatticeIntegralCoordsSpecStatement
import Definitions.hex_92.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocWDelAtrIffStatement
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
  GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PerQ.Co
end GlobalTheory.PerQ.Co
end


