-- Prove2me | Definitions.hex_4e.hex_4a.Def_Formalism_SharpRestriction_MuTuOfTuSize
-- name    : Formalism_SharpRestriction_MuTuOfTuSize
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:53.014766+00:00
-- url     : https://prove2.me/theorems/4e4aa0f1-b170-5dd8-b402-fcec3f4ee0ea
-- title:
--   Mu Tu Of Tu Size
-- statement:
--   Definitions and structural lemmas for Mu Tu Of Tu Size, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/MuTuOfTuSize.lean

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions
open Formalism.BasicNotions
def AllLinks {eps : ℝ} (Fm : FamP eps) (CV Cabs CH C0 eD eL : ℝ) : Prop :=
  LinkV Fm CV ∧ LinkShaFin Fm ∧ LinkN Fm ∧ LinkEta Fm ∧ LinkIRR Fm ∧ SmallLevelRankEq Fm ∧ LinkDIVt Fm Cabs CH ∧
    ((NuFullF Fm ∧ J.MuRank Fm) ∧ J.MuTu Fm ∧ J.MuDGam Fm) ∧
    LinkG Fm ∧ LinkS Fm C0 ∧ LinkGLOBAL Fm Cabs CH C0 eD eL
abbrev WithTw (𝒞 : FamClass) : FamClass := fun Fm => 𝒞 Fm ∧ TwGood Fm
end Formalism.MainNotions
end


