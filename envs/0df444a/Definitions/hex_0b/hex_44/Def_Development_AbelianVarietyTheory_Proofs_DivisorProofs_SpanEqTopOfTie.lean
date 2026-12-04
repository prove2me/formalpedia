-- Prove2me | Definitions.hex_0b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfTie
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfTie
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T13:59:38.018061+00:00
-- url     : https://prove2.me/theorems/0b445104-c6eb-5779-8121-83cb82159459
-- title:
--   Span Eq Top Of Tie
-- statement:
--   Definitions and structural lemmas for Span Eq Top Of Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfTie.lean

import Mathlib
import Definitions.hex_58.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePartBase
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ConjSpan
section General
open Formalism.IndefR.Bridge Formalism.L2.DIV
end General
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
open GlobalTheory.LiftLower
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.ConjSpan
end


