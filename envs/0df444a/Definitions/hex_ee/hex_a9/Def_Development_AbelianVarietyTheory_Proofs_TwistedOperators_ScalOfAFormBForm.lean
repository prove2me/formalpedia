-- Prove2me | Definitions.hex_ee.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScalOfAFormBForm
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScalOfAFormBForm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:40:17.477708+00:00
-- url     : https://prove2.me/theorems/eea94e92-560a-5a36-8863-60930de13cfe
-- title:
--   Scal Of AForm BForm
-- statement:
--   Definitions and structural lemmas for Scal Of AForm BForm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalOfAFormBForm.lean

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
namespace GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.LiftRows
end


