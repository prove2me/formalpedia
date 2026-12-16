-- Prove2me | Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T23:59:43.014904+00:00
-- url     : https://prove2.me/theorems/ddd869e3-235c-5226-ae7c-accb7b4ec4a0
-- title:
--   Decomposer input buffers and the unweighted update guard
-- statement:
--   The scheduler copies the original graph into the decomposer's buffer, forwards its updates, and checks the unit-weight promise before an insertion.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_a0.hex_8f.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildInputs
import Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Copy the natural fields of the root input to the decomposition
buffer. The same loop takes a four-field or two-field delivered update. -/
def copyDecomposerNatCode (base : ℕ) (update : Bool) : OnlineProgram :=
  [.core (.natBranch 11 8 (base+7) (base+1)),
   (if update then .updateNat 13 10 else .inputNat 13 10),
   .core (.natStore 12 13),.core (.natAdd 10 10 9),.core (.natAdd 12 12 9),
   .core (.natSub 11 11 9),.core (.jump base)]

private def decomposerDimensions : OnlineProgram :=
  [.core (.natConst 8 0),.inputNat 10 8,.core (.natConst 9 1),.inputNat 14 9,
   .core (.natConst 8 2),.inputNat 11 8,.core (.realConst 8 0),
   .core (.realAdd 14 6 8),.core (.realStore 57 7)]

private def writeUnitWeights (base : ℕ) : OnlineProgram :=
  [.core (.natBranch 11 8 (base+5) (base+1)),.core (.realStore 12 13),
   .core (.natAdd 12 12 9),.core (.natSub 11 11 9),.core (.jump base)]

/-- Initialize the decomposer at its own accuracy using the outer
unweighted graph. Save the additive accuracy for later births. -/
def decomposerInputSetup (base : ℕ) : OnlineProgram :=
  let init := decomposerDimensions ++ allocateChildInputCode.map .core
  let naturalSetup : OnlineProgram :=
    [.core (.natConst 10 3),.core (.natAdd 12 17 10),.core (.natSub 11 21 10)]
  let copy := copyDecomposerNatCode (base+init.length+naturalSetup.length) false
  let realSetup : OnlineProgram :=
    [.core (.natAdd 12 18 9),.core (.natSub 11 22 9),.core (.realConst 13 1)]
  (init ++ naturalSetup ++ copy ++ realSetup) ++
    writeUnitWeights (base+init.length+naturalSetup.length+copy.length+realSetup.length)

/-- Forward the delivered message to the decomposer. The outer game has
already checked the tag and arity. Its dedicated update cells are reused. -/
def decomposerUpdateSetup (base : ℕ) : OnlineProgram :=
  [.core (.natConst 8 0),.core (.natConst 9 1),.updateNat 13 8,
   .core (.natAdd 12 19 8),.core (.natConst 10 0),.core (.natBranch 13 8 (base+6) (base+11)),
   .core (.natConst 23 4),.core (.natConst 24 1),.updateReal 13 8,.core (.realStore 20 13),
   .core (.jump (base+13)),.core (.natConst 23 2),.core (.natConst 24 0),.core (.natAdd 11 23 8)] ++
   copyDecomposerNatCode (base+14) true

/-- The outer game accepts weights up to one. Stop before the decomposer
sees an insertion that falls outside the unweighted promise. -/
def unweightedUpdateGuard (base continuation : ℕ) : OnlineProgram :=
  [.core (.natConst 8 0),.updateNat 13 8,.core (.natBranch 13 8 (base+3) continuation),
   .updateReal 13 8,.core (.realConst 14 1),.core (.realBranch 13 14 (base+6) (base+7)),
   .core (.realBranch 14 13 continuation (base+7)),.core .halt]

set_option maxHeartbeats 1200000 in
/-- The root input buffer has the original vertex labels and edge IDs,
unit weights, and the decomposition tolerance in its real header. -/
structure DecomposerInputLayout (base edges : ℕ) (s : ArithmeticState) : Prop where
  initialNat : s.nr 17 = base
  initialReal : s.nr 18 = base
  updateNat : s.nr 19 = base+(3+3*edges)
  updateReal : s.nr 20 = base+(3+3*edges)
  lengthNat : s.nr 21 = 3+3*edges
  lengthReal : s.nr 22 = 1+edges

end AdaptiveRefresh.Main.Reduction


