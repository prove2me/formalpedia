-- Prove2me | Definitions.hex_f7.hex_e7.Def_AdaptiveRefresh_Main_RAMProgram
-- name    : AdaptiveRefresh_Main_RAMProgram
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-11T21:08:55.3176+00:00
-- url     : https://prove2.me/theorems/f7e79a18-3744-5a9e-95f6-2df44e522235
-- title:
--   Online RAM program for budgeted adaptive refresh
-- statement:
--   The program joins initialization to the repair and yield loop. At a yield, it exposes its sampled graph and handles an adversarial deletion before returning to repair.

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main
namespace AdaptiveRefresh.Main.RAMImplementation

/-- Read the counter and degree roots at nr140 and nr141. The counter
threshold is in rr140. Exit slots 9, 10, and 11 select counter repair,
degree repair, and yield. Both repair branches return the vertex in nr10. -/
def repairChoiceCode : List ArithmeticInstruction :=
  [.realLoad 80 140, .realBranch 140 80 2 4, .natLoad 10 140, .jump 9,
   .realLoad 80 141, .realConst 81 1, .realBranch 81 80 7 11, .natLoad 10 141,
   .jump 10]

/-- Recompute a maximum-counter summary at each ancestor after a leaf changes.
The two natural-memory regions store summaries and immutable parent links. -/
def counterPathKernel : List ArithmeticInstruction :=
  [.natConst 87 0,
   .natConst 89 1,
   .natBranch 85 87 21 3,
   .natAdd 82 86 85,
   .natAdd 88 85 85,
   .natAdd 80 86 88,
   .natAdd 81 80 89] ++
   counterSummaryKernel.map (relocateArithmetic 7) ++
   [.natAdd 88 84 85, .natLoad 85 88, .jump 2]

/-- Update leaf `width + u` of heap at `nr 86` to `(u, rr 63)` and restore ancestors via `counterPathKernel`.
Inputs: `nr 0 = 0`, `nr 21 = u`, `nr 86 = base`, `nr 113 = width`, `nr 118 = links`, `rr 63 = newVal`.
Exits at PC 28. -/
def heapLeafUpdateCode : List ArithmeticInstruction :=
  [ .natAdd 22 113 21
  , .natAdd 85 118 22
  , .natLoad 85 85
  , .natAdd 84 118 0
  , .natAdd 22 86 22
  , .natStore 22 21
  , .realStore 22 63
  ] ++ counterPathKernel.map (relocateArithmetic 7)

def phase1Arith : List ArithmeticInstruction :=
  [ .natAdd 21 10 0
  , .natAdd 86 135 0
  , .realConst 63 0
  ] ++ heapLeafUpdateCode.map (relocateArithmetic 3)

def phase2PrefixArith : List ArithmeticInstruction :=
  [ .natAdd 60 120 10
  , .natLoad 60 60
  , .natAdd 61 114 0
  , .natAdd 22 60 133
  , .realLoad 65 22
  , .realConst 63 0 ]

def phase4Arith : List ArithmeticInstruction :=
  [ .natAdd 22 117 62
  , .natLoad 22 22
  , .natAdd 21 108 22
  , .natLoad 21 21
  , .natBranch 21 10 5 9
  , .natBranch 10 21 6 9
  , .natAdd 21 109 22
  , .natLoad 21 21
  , .jump 9
  , .natAdd 22 113 21
  , .natAdd 22 135 22
  , .realLoad 63 22
  , .realAdd 63 63 65
  , .natAdd 86 135 0 ]

def phase45Arith : List ArithmeticInstruction :=
  phase4Arith ++ heapLeafUpdateCode.map (relocateArithmetic 14)

/-- Online contraction update for `u = nr 10`:
1. Zeros `u` in `counterHeapBase` (`nr 135`).
2. Loads `degG(u)` from `treeBase + 1` and consumes one uniform draw `rr 60`.
3. If `degG(u) > 0`, selects an incident leaf via `rankKernel`, finds its other endpoint `v`,
   and adds `degG(u)` to `counterHeapBase` at `v`.
Exits at PC 98. -/
def counterContractCode : OnlineProgram :=
  phase1Arith.map OnlineInstruction.core ++
  (phase2PrefixArith.map (relocateArithmetic 31)).map OnlineInstruction.core ++
  [ .uniform 60
  , .core (.realBranch 65 63 98 39) ] ++
  (rankKernel.map (relocateArithmetic 39)).map OnlineInstruction.core ++
  (phase45Arith.map (relocateArithmetic 56)).map OnlineInstruction.core

/-- Save the old half-edge IDs before a refresh destroys their linked list.
The slots may later be reused by the sampled graph; these IDs still index
the immutable table of input edges. -/
def saveIncidentCode : List ArithmeticInstruction :=
  [.natBranch 144 0 6 1,.natStore 145 144,.natAdd 146 105 144,
   .natLoad 144 146,.natAdd 145 145 133,.jump 0]

/-- Convert an integer-valued real `rr 60 = (x : ℝ)` with `x < 2 ^ (depth + 1)` into
the natural number `nr 40 = x` by greedy binary subtraction down from bit `depth = nr 13`.
Uses scratch registers `nr 16..19` and `rr 60, 64`. Exits at `pc = 17`. -/
def realToNatKernel : List ArithmeticInstruction :=
  [ .natConst 40 0,           -- 0: acc := 0
    .natConst 16 1,           -- 1: one := 1
    .natAdd 17 13 0,          -- 2: i := depth
    .natConst 18 1,           -- 3: natPow := 1
    .realConst 64 1,          -- 4: realPow := 1
    .natAdd 19 17 0,          -- 5: j := i
    .natBranch 19 0 11 7,     -- 6: if j ≤ 0 goto 11 else 7
    .natAdd 18 18 18,         -- 7: natPow *= 2
    .realAdd 64 64 64,        -- 8: realPow *= 2
    .natSub 19 19 16,         -- 9: j -= 1
    .jump 6,                  -- 10
    .realBranch 64 60 12 14,  -- 11: if realPow ≤ rem goto 12 else 14
    .realSub 60 60 64,        -- 12: rem -= realPow
    .natAdd 40 40 18,         -- 13: acc += natPow
    .natBranch 17 0 17 15,    -- 14: if i ≤ 0 goto 17 else 15
    .natSub 17 17 16,         -- 15: i -= 1
    .jump 3 ]                 -- 16

def rpPre : List ArithmeticInstruction :=
  [ .natAdd 144 104 10
  , .natLoad 144 144
  , .natAdd 145 137 0 ]

def rpMid : List ArithmeticInstruction :=
  [ .natAdd 147 145 0
  , .natAdd 55 120 10
  , .natLoad 55 55
  , .natAdd 56 114 0
  , .natAdd 57 117 0
  , .natAdd 58 138 0
  , .natAdd 41 139 0
  , .realConst 60 0
  , .realAdd 40 131 60
  , .natAdd 22 55 133
  , .realLoad 60 22
  , .natAdd 13 114 0 ]

/-- Save old incident half-edges of `u = nr 10` into `[worklistBase .. nr 147)`,
and load all `vertexRefreshProgram` inputs (`nr 40, 41, 55..58, rr 40`). Exits at PC 38. -/
def refreshPrepCode : List ArithmeticInstruction :=
  rpPre ++
  saveIncidentCode.map (relocateArithmetic 3) ++
  rpMid.map (relocateArithmetic 9) ++
  realToNatKernel.map (relocateArithmetic 21)

/-- Recompute `degreeViolationScore` at vertex `u = nr 21` and update `degreeHeapBase` (`nr 136`).
Inputs: `nr 0 = 0`, `nr 21 = u`, `nr 103 = degHBase`, `nr 113 = width`, `nr 114 = d`,
`nr 118 = links`, `nr 120 = table`, `nr 133 = 1`, `nr 136 = base`, `rr 20 = invWeight`, `rr 141 = thresh`.
Exits at PC 62. -/
def degreeVertexUpdateCode : List ArithmeticInstruction :=
  [ .natAdd 13 114 0
  , .natAdd 22 103 21
  , .natLoad 15 22
  ] ++
  natToRealKernel.map (relocateArithmetic 3) ++
  [ .realMul 61 60 20
  , .natAdd 22 120 21
  , .natLoad 22 22
  , .natAdd 22 22 133
  , .realLoad 62 22
  , .realBranch 61 62 28 26
  , .realSub 63 61 62
  , .jump 29
  , .realSub 63 62 61
  , .realBranch 63 141 30 32
  , .realConst 63 0
  , .jump 33
  , .realConst 63 1
  , .natAdd 86 136 0
  ] ++
  heapLeafUpdateCode.map (relocateArithmetic 34)

def wPre1 : List ArithmeticInstruction :=
  [ .natBranch 147 148 134 1
  , .natLoad 149 148
  , .natAdd 149 110 149
  , .natLoad 149 149
  , .natAdd 21 108 149
  , .natLoad 21 21 ]

def wMid : List ArithmeticInstruction :=
  [ .natAdd 21 109 149
  , .natLoad 21 21 ]

def wSuf2 : List ArithmeticInstruction :=
  [ .natAdd 148 148 133
  , .jump 0 ]

/-- Recompute and repair `degreeHeapBase` (`nr 136`) for both endpoints of every
half-edge ID in the worklist `[nr 148 .. nr 147)`. Exits at PC 134. -/
def worklistDegreeUpdateCode : List ArithmeticInstruction :=
  wPre1 ++
  degreeVertexUpdateCode.map (relocateArithmetic 6) ++
  wMid.map (relocateArithmetic 68) ++
  degreeVertexUpdateCode.map (relocateArithmetic 70) ++
  wSuf2

def lPre1 : List ArithmeticInstruction :=
  [ .natBranch 144 0 134 1
  , .natAdd 149 110 144
  , .natLoad 149 149
  , .natAdd 21 108 149
  , .natLoad 21 21 ]

def lMid : List ArithmeticInstruction :=
  [ .natAdd 21 109 149
  , .natLoad 21 21 ]

def lSuf2 : List ArithmeticInstruction :=
  [ .natAdd 149 105 144
  , .natLoad 144 149
  , .jump 0 ]

/-- Recompute and repair `degreeHeapBase` (`nr 136`) for both endpoints of every
half-edge in the active linked list starting at `nr 144`. Exits at PC 134. -/
def linkedDegreeUpdateCode : List ArithmeticInstruction :=
  lPre1 ++
  degreeVertexUpdateCode.map (relocateArithmetic 5) ++
  lMid.map (relocateArithmetic 67) ++
  degreeVertexUpdateCode.map (relocateArithmetic 69) ++
  lSuf2

def rpoPre : List ArithmeticInstruction :=
  [ .natAdd 21 10 0 ]

def rpoMid1 : List ArithmeticInstruction :=
  [ .natAdd 148 137 0 ]

def rpoMid2 : List ArithmeticInstruction :=
  [ .natAdd 144 104 10
  , .natLoad 144 144 ]

/-- Recompute and repair `degreeHeapBase` (`nr 136`) after `vertexRefreshProgram` on `u = nr 10`,
visiting `u`, old incident edges in `[worklistBase .. nr 147)`, and new incident edges at `nm[headHBase + u]`.
Exits at PC 334. -/
def refreshPostCode : List ArithmeticInstruction :=
  rpoPre ++
  degreeVertexUpdateCode.map (relocateArithmetic 1) ++
  rpoMid1.map (relocateArithmetic 63) ++
  worklistDegreeUpdateCode.map (relocateArithmetic 64) ++
  rpoMid2.map (relocateArithmetic 198) ++
  linkedDegreeUpdateCode.map (relocateArithmetic 200)

/-- Shared vertex-repair subroutine starting at absolute PC `544`, expecting `u = nr 10`.
Runs `counterContractCode`, `refreshPrepCode`, `rr 40 := 1 - p`, `vertexRefreshProgram`,
and `refreshPostCode`, then jumps back to the loop header at PC `532`. Length = 726. -/
def repairSubroutine : OnlineProgram :=
  [ .core (.natAdd 150 10 0) ] ++
  counterContractCode.map (OnlinePlacement.relocateOnline 545) ++
  refreshPrepCode.map (OnlineInstruction.core ∘ relocateArithmetic 643) ++
  [ .core (.realConst 40 1)
  , .core (.realSub 40 40 131)
  , .core (.jump 836) ] ++
  (vertexRefreshProgram []).map (OnlinePlacement.relocateOnline 684) ++
  [ .core (.natAdd 10 150 0) ] ++
  refreshPostCode.map (OnlineInstruction.core ∘ relocateArithmetic 935) ++
  [ .core (.jump 532) ]

/-- On entry, registers 70 and 71 select the first endpoint tree and leaf.
Registers 74 and 75 hold the second pair. The real decrement is in register 70. -/
def deleteEndpointPaths : List ArithmeticInstruction :=
  rankUpdateKernel ++ [.natAdd 70 74 0,.natAdd 71 75 0] ++
    rankUpdateKernel.map (relocateArithmetic 9)

/-- Decode a delivered deletion and load the two endpoint paths. The
identifier table stores dense indices plus one. The per-edge leaf tables
distinguish parallel edges with the same pair of endpoints. -/
def deletionLookup : OnlineProgram :=
  [.core (.natConst 14 1), .updateNat 13 14,
   .core (.natAdd 13 119 13), .core (.natLoad 20 13),
   .core (.natSub 20 20 14),
   .core (.natAdd 13 108 20), .core (.natLoad 10 13),
   .core (.natAdd 13 109 20), .core (.natLoad 11 13),
   .core (.natAdd 13 120 10), .core (.natLoad 70 13),
   .core (.natAdd 13 120 11), .core (.natLoad 74 13),
   .core (.natAdd 13 121 20), .core (.natLoad 71 13),
   .core (.natAdd 13 122 20), .core (.natLoad 75 13),
   .core (.realConst 70 (-1))]

def onlineDeletion (tail : OnlineProgram) : OnlineProgram :=
  placedOnlineBlock deletionLookup deleteEndpointPaths tail

/-- Yield and deletion branch starting at absolute PC `1270` (`544 + 726`).
Emits output on `.yield`, updates active incident trees via `onlineDeletion`,
refreshes endpoint `v` in the degree heap, restores `u` in `nr 10`, and jumps to `544`. -/
def yieldSubroutine : OnlineProgram :=
  [ .yield ] ++
  (onlineDeletion []).map (OnlinePlacement.relocateOnline 1271) ++
  [ .core (.natAdd 150 10 0)
  , .core (.natAdd 21 11 0) ] ++
  degreeVertexUpdateCode.map (OnlineInstruction.core ∘ relocateArithmetic 1307) ++
  [ .core (.natAdd 10 150 0)
  , .core (.jump 544) ]

/-- Complete loop body appended to `heapInitFront K` at PC `532`. -/
def sampledLoopTail : OnlineProgram :=
  repairChoiceCode.map (OnlineInstruction.core ∘ relocateArithmetic 532) ++
  [ .core (.jump 544)
  , .core (.jump 544)
  , .core (.jump 1270) ] ++
  repairSubroutine ++
  yieldSubroutine

/-- Complete adaptive-sparsifier online RAM program. -/
def sampledRefreshProgram (K : ℕ) : OnlineProgram :=
  heapInitFront K sampledLoopTail

end AdaptiveRefresh.Main.RAMImplementation


