-- Prove2me | Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T01:45:41.211779+00:00
-- url     : https://prove2.me/theorems/cbbd12f9-739f-540e-b0e4-393914dfa9a9
-- title:
--   Dense scheduler start and boot layout
-- statement:
--   Place the arena setup and the decomposer boot code after the dense dispatcher.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_19.hex_31.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseStart
import Definitions.hex_4b.hex_7f.Def_AdaptiveRefresh_Main_Reduction_SchedulerArena
import Definitions.hex_15.hex_67.Def_AdaptiveRefresh_Main_Reduction_SchedulerSamplerConfiguration
import Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
import Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs
import Definitions.hex_cc.hex_ea.Def_AdaptiveRefresh_Main_Reduction_SchedulerDirectory
import Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
import Definitions.hex_ea.hex_82.Def_AdaptiveRefresh_Main_Reduction_SchedulerActivationLaw

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private def initializedFront (C K : ℕ) : OnlineProgram :=
  unweightedSchedulerProgram (schedulerParameterProgram C K [])

def denseSchedulerWithArena (C K d : ℕ) (continuation : OnlineProgram) : OnlineProgram :=
  let arena := schedulerArenaCode d
  schedulerParameterProgram C K (embedCoreBlock [] arena (continuation.map (relocateOnline arena.length)))

def schedulerInitializedPrefix (C K d : ℕ) : OnlineProgram :=
  embedCoreBlock (initializedFront C K) (schedulerArenaCode d) []

def relativeSchedulerInstruction (base : ℕ) : OnlineInstruction → OnlineInstruction
  | .core (.natBranch x y a b) => .core (.natBranch x y (a-base) (b-base))
  | .core (.realBranch x y a b) => .core (.realBranch x y (a-base) (b-base))
  | .core (.jump a) => .core (.jump (a-base))
  | op => op

def SchedulerTargetsAtLeast (base : ℕ) : OnlineInstruction → Prop
  | .core (.natBranch _ _ a b) | .core (.realBranch _ _ a b) => base ≤ a ∧ base ≤ b
  | .core (.jump a) => base ≤ a
  | _ => True

private def coreAt (start : ℕ) (code : List ArithmeticInstruction) : OnlineProgram :=
  code.map (fun op => .core (relocateBranch start op))

def schedulerBootCode (base K decomposerEntry : ℕ) : OnlineProgram :=
  let strength := (samplingStrengthCode K).map .core
  let setupLog := coreAt (base+strength.length) storeLogArenaCode
  strength ++ setupLog ++ decomposerInputSetup (base+strength.length+setupLog.length) ++
    [.core (.jump decomposerEntry)]

def frameRemovalAddress (bits base key : ℕ) : ℕ :=
  contextAddress bits 0 (base+8*key+7)

structure SchedulerEmptyLedger (s : ArithmeticState) : Prop where
  count : s.nm 0 = 0
  bank : ∀ i, (∀ j, i ≠ 8*j+5) → contextBankView s.nm (s.nr 56) (s.nr 2) 0 i = 0
  allocation : s.nr 59 = 2
  fresh : ∀ ctx < 2^s.nr 2, 2 ≤ ctx → ∀ i,
    contextBankView s.nm (s.nr 56) (s.nr 2) ctx i = 0 ∧ contextBankView s.rm (s.nr 56) (s.nr 2) ctx i = 0

end AdaptiveRefresh.Main.Reduction


