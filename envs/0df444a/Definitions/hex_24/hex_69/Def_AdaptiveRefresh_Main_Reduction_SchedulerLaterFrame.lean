-- Prove2me | Definitions.hex_24.hex_69.Def_AdaptiveRefresh_Main_Reduction_SchedulerLaterFrame
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerLaterFrame
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-17T00:08:19.68613+00:00
-- url     : https://prove2.me/theorems/2469b3ea-43ff-55eb-8c1b-e25180ab3886
-- title:
--   Installed scheduler update-frame certificates
-- statement:
--   Define the protected-address program and the certificate returned by each replayed sampler edit.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_f2.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerRuntimeCarryBatch
import Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch
import Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
import Definitions.hex_8a.hex_ff.Def_AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open MeasureTheory

namespace AdaptiveRefresh.Main.Reduction

def bernsteinGuardAddresses (start : ℕ) (addresses : List ℕ) (code : OnlineProgram) : OnlineProgram :=
  code.mapIdx fun i instruction => if start+i ∈ addresses then .core .halt else instruction

structure Bernstein59EditReceipt
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P : OnlineProgram) (regs : List (Bool × ℕ))
    (entry childPC bits floor slots limit n m T strength maxBirth birthRate eraseRate : ℕ)
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy)
    (origin : ArithmeticState) (Keep : InteractionState → (Fin (slots+1) → BucketTape) → Prop)
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (Lifetime : ∀ {pieces : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs pieces q → List ChildWorkAccount → Prop)
    (baseRecords baseWork inputBase records spent : ℕ)
    (scan : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape) where
  ticks : ℕ
  next : SchedulerPassInvariant regs entry childPC bits 1 floor rows
    (advanceFrameReplay scan edit) rest
    ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
  archive : BernsteinSamplerArchive strength maxBirth slots B η next.pieces
    ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).2 authority
  memory : BernsteinReplayMemory false limit origin
    ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine
  outputs : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.outputs = s.outputs
  graph : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.G = s.G
  work : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.work = s.work+ticks
  allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59 =
    s.machine.nr 59+(if edit.creates then 1 else 0)
  kept : Keep ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).2
  account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
    (records+pieceEditRecords edit) (spent+ticks)
    ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine
  lifetime : Lifetime next.pieces account.charge.charge.accounts
  observed : Observe ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1 next.pieces
    ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).2

end AdaptiveRefresh.Main.Reduction


