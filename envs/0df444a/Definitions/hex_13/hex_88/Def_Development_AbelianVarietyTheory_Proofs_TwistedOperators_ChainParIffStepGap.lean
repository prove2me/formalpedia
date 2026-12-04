-- Prove2me | Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:49:53.04526+00:00
-- url     : https://prove2.me/theorems/13881070-8ca5-5e48-b829-ba2f7d9d3662
-- title:
--   Chain Par Iff Step Gap
-- statement:
--   Definitions and structural lemmas for Chain Par Iff Step Gap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParIffStepGap.lean

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0d.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilSignShift
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilSignShift (NcGapGt NcGapGe minSig shiftPar alV alW lamS lamT StepGap StepWeil VacVec fockOf)
namespace GlobalTheory.Chain.ItPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section HC
variable {R : Ranks} (P : HCParam R)
abbrev Idx (R : Ranks) (j : ℕ) : Type := Fin (R.k - 1) ⊕ Fin R.m ⊕ ({i : Fin R.m // (i : ℕ) < j} × Fin R.t)
def val (j : ℕ) : Idx R j → ℚ
  | .inl i => P.v i
  | .inr (.inl i) => -P.b i
  | .inr (.inr x) => -P.e x.1.1 + ((R.t : ℚ) - 1) / 2 - (x.2.1 : ℚ)
def sgn (R : Ranks) (j : ℕ) : Idx R j → Bool
  | .inl _ => true
  | .inr (.inl i) => decide (i.1 ≤ j ∨ Even (i.1 - j))
  | .inr (.inr _) => true
end HC
variable {D : D7}
end GlobalTheory.Chain.ItPairCompare
end


