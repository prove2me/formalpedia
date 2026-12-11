-- Prove2me | Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode
-- name    : AdaptiveRefresh_Main_RAMInitRefreshCode
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-11T21:07:45.172316+00:00
-- url     : https://prove2.me/theorems/d41c3a6b-8507-5bc9-950b-367b85e3a8a2
-- title:
--   RAM instructions for initialization and vertex resampling
-- statement:
--   These blocks initialize the forests and heaps and implement vertex resampling. They combine rank sampling and the geometric-gap collector with deletion and insertion of sampled edge IDs.

import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main
namespace AdaptiveRefresh.Main.RAMImplementation

/-- Load `η` into `rr 45` and set `nr 15 := max 2 m`. Exits at PC 4 in ≤ 4 steps. -/
def forestPrepOnline : OnlineProgram :=
  [ .inputReal 45 0
  , .core (.natConst 15 2)
  , .core (.natBranch 15 111 3 4)
  , .core (.natAdd 15 111 0) ]

/-- The table at nr120 maps a vertex to the start of its sparse rank tree.
The tree arena is reserved by adding a fixed stride per vertex, without
visiting or clearing its inactive cells. -/
def vertexBasesCode : List ArithmeticInstruction :=
  [.natBranch 100 157 6 1,.natStore 155 156,.natAdd 155 155 133,
   .natAdd 156 156 134,.natAdd 157 157 133,.jump 0]

/-- Fixed address calculation after the inverse edge-ID directory. Registers
121 and 122 share one leaf-index table because both endpoints use the same
dense global edge index. -/
def forestAddressSetup : List ArithmeticInstruction :=
  [.natAdd 120 151 0,.natAdd 117 120 100,.natAdd 121 117 134,.natAdd 122 121 0,
   .natAdd 118 121 111,.natAdd 153 118 134,.natAdd 155 120 0,.natAdd 156 153 0,.natConst 157 0]

def forestAddressCode : List ArithmeticInstruction :=
  placedArithBlock forestAddressSetup vertexBasesCode []

/-- Consume the two outputs of the verified logarithm kernel and the
stored sampling weight. Register 45 contains the original accuracy. -/
def forestParamCode (K : ℕ) : List ArithmeticInstruction :=
  [.natConst 133 1,.natAdd 114 16 133,.natAdd 113 17 17,.natAdd 134 113 113,
   .realConst 143 1,.realAdd 143 143 60,.realMul 143 143 143,
   .realConst 144 ((10000*K : ℕ) : ℚ),.realMul 143 144 143,
   .realMul 144 45 45,.realDiv 143 143 144,.realMul 143 143 20,
   .realConst 144 8,.realMul 140 144 143,.realMul 141 45 143,
   .realConst 144 2,.realDiv 141 141 144]

/-- The input block has already read η and m into rr45 and nr15.
The logarithm supplies both the heap width and the repair thresholds. -/
def forestCapacityCode (K : ℕ) : List ArithmeticInstruction :=
  placedArithBlock log2Kernel (forestParamCode K) []

def forestLoopTail : List ArithmeticInstruction :=
  [.natAdd 150 150 133,.natBranch 112 150 46 0]

def loadEndpointTree (fieldReg : ℕ) : List ArithmeticInstruction :=
  [.natAdd 75 113 150,.natAdd 71 75 0,.natAdd 76 118 0,.natAdd 70 fieldReg 150,
   .natLoad 70 70,.natAdd 70 120 70,.natLoad 70 70]

/-- Read parent links from natural memory and add the same signed change to
each real count along the path. A parent link of zero ends the traversal. -/
def rankUpdateKernel : List ArithmeticInstruction :=
  [ .natConst 72 0,
    .natAdd 73 70 71,
    .realLoad 71 73,
    .realAdd 71 71 70,
    .realStore 73 71,
    .natLoad 71 73,
    .natBranch 71 72 7 1 ]

/-- Copy parent links only on one occupied path. Register 76 names a shared
parent table and 70 names the destination vertex's tree. -/
def copyParentPathKernel : List ArithmeticInstruction :=
  [ .natBranch 71 0 6 1, .natAdd 73 76 71, .natAdd 74 70 71,
    .natLoad 71 73, .natStore 74 71, .jump 0 ]

/-- Initialize one endpoint's local links and counts for a new edge. The
caller supplies the same leaf in registers 71 and 75. -/
def sparseTreeInsertKernel : List ArithmeticInstruction :=
  copyParentPathKernel ++ [.natAdd 71 75 0,.realConst 70 1] ++
    rankUpdateKernel.map (relocateArithmetic 8)

/-- `fieldReg` is 108 for the first endpoint and 109 for the second. -/
def insertDenseEndpointCode (fieldReg : ℕ) : List ArithmeticInstruction :=
  placedArithBlock (loadEndpointTree fieldReg) sparseTreeInsertKernel []

def insertEdgeTreesCode : List ArithmeticInstruction :=
  placedArithBlock (insertDenseEndpointCode 108) (insertDenseEndpointCode 109) []

def buildForestCode : List ArithmeticInstruction := insertEdgeTreesCode ++ forestLoopTail

def buildForestSetup : List ArithmeticInstruction :=
  [.natConst 150 0, .jump 47]

def buildForestEntry : List ArithmeticInstruction :=
  placedArithBlock buildForestSetup buildForestCode []

/-- Populate the leaf-to-dense (`nr 117 + width + j ↦ j`) and dense-to-leaf
(`nr 121 + j ↦ width + j`) tables for `0 ≤ j < nr 112`. -/
def forestLeafTablesCode : List ArithmeticInstruction :=
  [ .natConst 150 0,
    .natBranch 112 150 9 2,
    .natAdd 154 113 150,
    .natAdd 155 117 154,
    .natStore 155 150,
    .natAdd 155 121 150,
    .natStore 155 154,
    .natAdd 150 150 133,
    .jump 1 ]

def parentSetup : List ArithmeticInstruction :=
  [.natConst 14 1,.natAdd 77 113 0,.natConst 78 0,.natAdd 79 118 0]

/-- Fill two sibling entries with their common parent in each iteration.
The template is shared by all vertex trees. -/
def heapParentTableKernel : List ArithmeticInstruction :=
  [.natBranch 77 78 7 1, .natStore 79 78, .natAdd 79 79 14,
   .natStore 79 78, .natAdd 79 79 14, .natAdd 78 78 14, .jump 0]

def forestParentCode : List ArithmeticInstruction :=
  placedArithBlock parentSetup heapParentTableKernel []

def forestBuildArith (K : ℕ) : List ArithmeticInstruction :=
  forestCapacityCode K ++
  forestAddressCode.map (relocateArithmetic 28) ++
  forestParentCode.map (relocateArithmetic 43) ++
  forestLeafTablesCode.map (relocateArithmetic 54) ++
  buildForestEntry.map (relocateArithmetic 63)

def forestInitPrefix (K : ℕ) : OnlineProgram :=
  placedOnlineBlock forestPrepOnline (forestBuildArith K) []

def forestInitTail (K : ℕ) (tail : OnlineProgram) : OnlineProgram :=
  (forestInitPrefix K).map (OnlinePlacement.relocateOnline 294) ++ tail

def forestInitFront (K : ℕ) (tail : OnlineProgram) : OnlineProgram :=
  indexedScanFront K (forestInitTail K tail)

/-- Allocate `counterHeapBase`, `degreeHeapBase`, `worklistBase`, `posStart`, `gapScratchBase`,
and root pointers `nr 140`, `nr 141`. Exits at PC 12 in 12 steps. -/
def heapAddrCode : List ArithmeticInstruction :=
  [ .natAdd 135 156 0
  , .natAdd 140 135 133
  , .natAdd 136 135 134
  , .natAdd 141 136 133
  , .natAdd 137 136 134
  , .natAdd 138 137 111
  , .natAdd 138 138 111
  , .natAdd 138 138 133
  , .natAdd 138 138 133
  , .natAdd 139 138 111
  , .natAdd 139 139 133
  , .natAdd 139 139 133 ]

/-- Combine maximum-counter summaries stored at the addresses in registers
80 and 81, writing the result at register 82. Child order breaks ties. -/
def counterSummaryKernel : List ArithmeticInstruction :=
  [ .realLoad 80 80,
    .realLoad 81 81,
    .realBranch 81 80 3 7,
    .realStore 82 80,
    .natLoad 83 80,
    .natStore 82 83,
    .jump 11,
    .realStore 82 81,
    .natLoad 83 81,
    .natStore 82 83,
    .jump 11 ]

/-- Build a max-heap bottom-up from leaf values `[width .. 2*width - 1]` and root `base + 0`.
Inputs: `nr 0 = 0`, `nr 86 = base`, `nr 85 = width - 1`. Exits at PC 20. -/
def heapBottomUpCode : List ArithmeticInstruction :=
  [ .natConst 87 0
  , .natConst 89 1
  , .natBranch 85 87 20 3
  , .natAdd 82 86 85
  , .natAdd 88 85 85
  , .natAdd 80 86 88
  , .natAdd 81 80 89 ] ++
  counterSummaryKernel.map (relocateArithmetic 7) ++
  [ .natSub 85 85 89
  , .jump 2 ]

/-- Fill leaf and sentinel entries of `counterHeapBase` (`nr 135`). Exits at PC 16. -/
def counterLeavesCode : List ArithmeticInstruction :=
  [ .natStore 135 0
  , .realConst 60 0
  , .realStore 135 60
  , .realConst 61 (-1)
  , .natConst 21 0
  , .natBranch 113 21 16 6
  , .natAdd 22 113 21
  , .natAdd 22 135 22
  , .natBranch 100 21 12 9
  , .natStore 22 21
  , .realStore 22 60
  , .jump 14
  , .natStore 22 0
  , .realStore 22 61
  , .natAdd 21 21 133
  , .jump 5 ]

def counterHeapInitCode : List ArithmeticInstruction :=
  counterLeavesCode ++
  [ .natAdd 86 135 0, .natSub 85 113 133 ] ++
  heapBottomUpCode.map (relocateArithmetic 18)

/-- Fill leaf and sentinel entries of `degreeHeapBase` (`nr 136`). Exits at PC 51. -/
def degreeLeavesCode : List ArithmeticInstruction :=
  [ .natStore 136 0
  , .realConst 60 0
  , .realStore 136 60
  , .realConst 65 (-1)
  , .natAdd 13 114 0
  , .natConst 21 0
  , .natBranch 113 21 51 7
  , .natBranch 100 21 45 8
  , .natAdd 22 103 21
  , .natLoad 15 22
  ] ++
  natToRealKernel.map (relocateArithmetic 10) ++
  [ .realMul 61 60 20
  , .natAdd 22 120 21
  , .natLoad 22 22
  , .natAdd 22 22 133
  , .realLoad 62 22
  , .realBranch 61 62 35 33
  , .realSub 63 61 62
  , .jump 36
  , .realSub 63 62 61
  , .realBranch 63 141 37 39
  , .realConst 63 0
  , .jump 40
  , .realConst 63 1
  , .natAdd 22 113 21
  , .natAdd 22 136 22
  , .natStore 22 21
  , .realStore 22 63
  , .jump 49
  , .natAdd 22 113 21
  , .natAdd 22 136 22
  , .natStore 22 0
  , .realStore 22 65
  , .natAdd 21 21 133
  , .jump 6 ]

def degreeHeapInitCode : List ArithmeticInstruction :=
  degreeLeavesCode ++
  [ .natAdd 86 136 0, .natSub 85 113 133 ] ++
  heapBottomUpCode.map (relocateArithmetic 53)

/-- Complete heap initialization arithmetic block:
`heapAddrCode` (12) ++ `counterHeapInitCode` (38) ++ `degreeHeapInitCode` (73). Exits at PC 123. -/
def heapInitCode : List ArithmeticInstruction :=
  heapAddrCode ++
  counterHeapInitCode.map (relocateArithmetic 12) ++
  degreeHeapInitCode.map (relocateArithmetic 50)

def heapInitTail (K : ℕ) (tail : OnlineProgram) : OnlineProgram :=
  heapInitCode.map (OnlineInstruction.core ∘ relocateArithmetic 409) ++ tail

def heapInitFront (K : ℕ) (tail : OnlineProgram) : OnlineProgram :=
  forestInitFront K (heapInitTail K tail)

/-- An arithmetic kernel executes with its original semantics at the beginning
of an online program. Its entry and exit use the shared register state. -/
def onlineCorePrefix (code : List ArithmeticInstruction) (tail : OnlineProgram) : OnlineProgram :=
  code.map OnlineInstruction.core ++ tail

/-- The natural and real scratch registers for one dyadic skip. Register 40
contains the list length, natural register 41 is the table base, and real
registers 40 and 41 hold the failure probability and uniform draw. The result
is in natural register 42 at the exit address 25. -/
def gapKernel : List ArithmeticInstruction :=
  [ .natConst 43 0,
    .natConst 44 1,
    .natConst 42 0,
    .natConst 45 1,
    .natAdd 47 41 43,
    .realConst 42 1,
    .realMul 43 40 42,
    .natBranch 45 40 8 14,
    .natStore 47 45,
    .realStore 47 43,
    .natAdd 47 47 44,
    .natAdd 45 45 45,
    .realMul 43 43 43,
    .jump 7,
    .natBranch 47 41 25 15,
    .natSub 47 47 44,
    .natLoad 45 47,
    .natAdd 46 42 45,
    .natBranch 46 40 19 14,
    .realLoad 43 47,
    .realMul 44 42 43,
    .realBranch 44 41 14 22,
    .natAdd 42 46 43,
    .realMul 42 42 43,
    .jump 14 ]

namespace GuardedGapCollector

/-- Input/output cursors occupy natural registers 52 and 51. The collector
stores selected positions contiguously, with a draw only while the input has entries left. Enter at 32 and return at 35. -/
def gapCollectorCode : OnlineProgram :=
  [ .core (.natBranch 40 42 35 26),
    .core (.natAdd 52 52 42),
    .core (.natStore 51 52),
    .core (.natAdd 51 51 44),
    .core (.natAdd 52 52 44),
    .core (.natSub 40 40 42),
    .core (.natSub 40 40 44),
    .core (.natBranch 40 43 35 33),
    .uniform 41,
    .core (.jump 0) ]

def gapCollectorProgram (tail : OnlineProgram) : OnlineProgram :=
  onlineCorePrefix gapKernel (gapCollectorCode ++ tail)

end GuardedGapCollector

/-- Read-only rank lookup. The caller provides the real count tree base,
depth, and a uniform draw in natural registers 60 and 61 and real register 60.
The selected leaf is natural register 62 at exit address 17. -/
def rankKernel : List ArithmeticInstruction :=
  [ .natConst 66 0,
    .natConst 65 1,
    .natConst 62 1,
    .natAdd 63 60 62,
    .realLoad 61 63,
    .realMul 62 60 61,
    .natBranch 61 66 17 7,
    .natAdd 64 62 62,
    .natAdd 63 60 64,
    .realLoad 61 63,
    .realBranch 61 62 13 11,
    .natAdd 62 64 66,
    .jump 15,
    .natAdd 62 64 65,
    .realSub 62 62 61,
    .natSub 61 61 65,
    .jump 6 ]

def batchHead : List ArithmeticInstruction :=
  [ .natBranch 11 10 111 1,
    .natLoad 15 10 ]

def batchPrepRank : List ArithmeticInstruction :=
  [ .natConst 16 1,
    .natAdd 17 12 16,
    .realLoad 63 17,
    .realDiv 60 60 63,
    .natAdd 60 12 0,
    .natAdd 61 13 0 ]

def batchLoadEdge : List ArithmeticInstruction :=
  [ .natAdd 17 14 62,
    .natLoad 20 17 ]

def batchTail : List ArithmeticInstruction :=
  [ .natAdd 10 10 16,
    .jump 0 ]

/-- Relocated loop that inserts edges selected by ranks in `nm[nr 10 .. nr 11)`.
Expects `nr 12 = treeBase`, `nr 13 = depth`, `nr 14 = leafEdgeBase`, `rr 20 = wNew`,
and `SampledBaseRegs b nr`. Exits at `pc = 111`. -/
def sampledBatchInsertKernel : List ArithmeticInstruction :=
  batchHead ++
  natToRealKernel.map (relocateArithmetic 2) ++
  batchPrepRank ++
  rankKernel.map (relocateArithmetic 25) ++
  batchLoadEdge ++
  sampledInsertKernel.map (relocateArithmetic 44) ++
  batchTail

def delMetaLoadCode : List ArithmeticInstruction :=
  [ .natConst 23 1,
    .natLoad 29 0,
    .natSub 21 29 23,
    .natAdd 30 0 102,
    .natAdd 31 30 20,
    .natLoad 27 31,
    .natSub 22 27 23,
    .natAdd 32 0 101,
    .natAdd 33 32 21,
    .natLoad 28 33 ]

def delMetaWriteCode : List ArithmeticInstruction :=
  [ .natStore 0 21,
    .natAdd 33 32 22,
    .natStore 33 28,
    .natAdd 34 30 28,
    .natStore 34 27,
    .natStore 31 0 ]

def delCopyCode : List ArithmeticInstruction :=
  [ .natAdd 29 21 21,
    .natAdd 29 29 21,
    .natAdd 29 29 23,
    .natLoad 30 29,
    .natAdd 29 29 23,
    .natLoad 31 29,
    .natAdd 29 29 23,
    .natLoad 32 29,
    .realLoad 21 21,
    .natAdd 33 22 22,
    .natAdd 33 33 22,
    .natAdd 33 33 23,
    .realStore 22 21,
    .natStore 33 30,
    .natAdd 33 33 23,
    .natStore 33 31,
    .natAdd 33 33 23,
    .natStore 33 32 ]

def delDegLinkCode : List ArithmeticInstruction :=
  [ .natAdd 24 0 108,
    .natAdd 24 24 20,
    .natLoad 24 24,
    .natAdd 25 0 109,
    .natAdd 25 25 20,
    .natLoad 25 25,
    .natAdd 27 0 103,
    .natAdd 28 27 24,
    .natLoad 29 28,
    .natAdd 30 27 25,
    .natLoad 31 30,
    .natSub 29 29 23,
    .natStore 28 29,
    .natSub 31 31 23,
    .natStore 30 31,
    .natAdd 26 0 104,
    .natAdd 90 26 24,
    .natAdd 91 0 105,
    .natAdd 92 0 106,
    .natAdd 93 20 20,
    .natAdd 93 93 23 ]

def delMidCode : List ArithmeticInstruction :=
  [ .natAdd 90 26 25,
    .natAdd 93 93 23 ]

/-- Unlink half-edge `nr 93` (positive) from doubly-linked list at `headAddr = nr 90`,
with `nextBase = nr 91`, `prevBase = nr 92`, assuming `nr 0 = 0`. Exits at `pc = 14`. -/
def halfUnlinkKernel : List ArithmeticInstruction :=
  [ .natAdd 94 92 93,
    .natLoad 95 94,
    .natAdd 96 91 93,
    .natLoad 97 96,
    .natStore 94 0,
    .natStore 96 0,
    .natBranch 95 0 7 9,
    .natStore 90 97,
    .jump 11,
    .natAdd 98 91 95,
    .natStore 98 97,
    .natBranch 97 0 14 12,
    .natAdd 99 92 97,
    .natStore 99 95 ]

def sampledDeleteKernel : List ArithmeticInstruction :=
  delMetaLoadCode ++
  delMetaWriteCode.map (relocateArithmetic 10) ++
  delCopyCode.map (relocateArithmetic 16) ++
  delDegLinkCode.map (relocateArithmetic 34) ++
  halfUnlinkKernel.map (relocateArithmetic 55) ++
  delMidCode.map (relocateArithmetic 69) ++
  halfUnlinkKernel.map (relocateArithmetic 71)

def removeIncidentHeaderCode : List ArithmeticInstruction :=
  [ .natAdd 11 0 104,
    .natAdd 11 11 10,
    .natLoad 11 11,
    .natBranch 11 0 93 4,
    .natAdd 12 0 110,
    .natAdd 12 12 11,
    .natLoad 20 12 ]

def removeIncidentKernel : List ArithmeticInstruction :=
  removeIncidentHeaderCode ++
  sampledDeleteKernel.map (relocateArithmetic 7) ++
  [ .jump 0,
    .halt ]

/-- The 93-instruction prefix of `removeIncidentKernel` ending just before `.halt` at index 93. -/
def removeIncidentLoopCode : List ArithmeticInstruction :=
  removeIncidentKernel.take 93

def refreshAfterGapArith : List ArithmeticInstruction :=
  [ .natAdd 12 55 0,
    .natAdd 13 56 0,
    .natAdd 14 57 0,
    .natAdd 10 58 0,
    .natAdd 11 51 0 ]

def refreshPrepGapArith : List ArithmeticInstruction :=
  [ .natConst 43 0,
    .natConst 44 1,
    .natAdd 51 58 0,
    .natConst 52 0 ]

def refreshBody : OnlineProgram :=
  refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
  sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
  [ .core (.jump 250) ] ++
  removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152) ++
  refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245) ++
  [ .core (.jump 32) ]

/-- Relocated vertex-refresh subroutine embedded into any `tail : OnlineProgram`.
Starts at `pc = 152` and exits at `pc = 250`. -/
def vertexRefreshProgram (tail : OnlineProgram) : OnlineProgram :=
  GuardedGapCollector.gapCollectorProgram (refreshBody ++ tail)

end AdaptiveRefresh.Main.RAMImplementation


