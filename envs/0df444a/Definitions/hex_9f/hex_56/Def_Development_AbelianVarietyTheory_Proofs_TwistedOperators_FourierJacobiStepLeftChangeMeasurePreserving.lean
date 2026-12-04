-- Prove2me | Definitions.hex_9f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiStepLeftChangeMeasurePreserving
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiStepLeftChangeMeasurePreserving
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:17:13.068629+00:00
-- url     : https://prove2.me/theorems/9f5606db-ccff-5ae8-be99-44d0dd339acc
-- title:
--   Fourier Jacobi Step Left Change Measure Preserving
-- statement:
--   Definitions and structural lemmas for Fourier Jacobi Step Left Change Measure Preserving, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiStepLeftChangeMeasurePreserving.lean

import Mathlib
import Definitions.hex_e9.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepLin
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodStepInvMulPointShapeStatement
import Definitions.hex_6f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationDetStageVariablesEmbedGLEqOneStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
noncomputable section
namespace GlobalTheory.StepLeft
open Classical
end GlobalTheory.StepLeft
namespace GlobalTheory.StepLeft
open Classical
end GlobalTheory.StepLeft
end


