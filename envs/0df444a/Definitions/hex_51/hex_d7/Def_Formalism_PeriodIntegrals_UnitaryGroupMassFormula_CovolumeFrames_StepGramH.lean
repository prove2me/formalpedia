-- Prove2me | Definitions.hex_51.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepGramH
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepGramH
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:51:41.751869+00:00
-- url     : https://prove2.me/theorems/51d7a4ff-4b96-54c1-9bb1-87beea507c54
-- title:
--   Step Gram H
-- statement:
--   Definitions and structural lemmas for Step Gram H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovolumeFrames/StepGramH.lean

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataVolumesW
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets Formalism.L2.SG.Volumes Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
def StepCM : Prop := ∀ {D : D7} (X : HidaSetting D), IsCMExt X.B.I.F X.B.I.E X.B.I.cm.sig
def StepHerm : Prop := ∀ {D : D7} (X : HidaSetting D), IsHermND X.B.I.cm.sig X.B.I.J
def StepSize : Prop := ∀ {D : D7} (X : HidaSetting D), 2 * D.R.rS + 4 ≤ X.B.I.n
def StepGramH : Prop := ∀ {D : D7} (X : HidaSetting D) (u : D.what₂.Word),
  (∀ i j, X.B.I.cm.sig (gramE X.B.I.cm.sig X.B.I.J (tupH (frameOf X u)) j i) =
    gramE X.B.I.cm.sig X.B.I.J (tupH (frameOf X u)) i j) →
  (gramE X.B.I.cm.sig X.B.I.J (tupH (frameOf X u))).det ≠ 0
def VolStabX : Prop := ∀ {D : D7} (X : HidaSetting D),
  VolStab X.B.I.F X.B.I.E X.B.I.cm.sig X.B.I.n X.B.I.J
end MassDataVolumesW


