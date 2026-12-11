-- Prove2me | Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode
-- name    : AdaptiveRefresh_Main_RAMScanCode
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-11T19:21:35.851346+00:00
-- url     : https://prove2.me/theorems/e70a379e-def5-59d4-9b65-c5bc404016c4
-- title:
--   RAM instructions for dispatch and initial sampling
-- statement:
--   The RAM instruction blocks compute the sampling rate, dispatch the exact-storage branch, and perform the initial scan. The code takes the budget parameter as input and is independent of the graph size and capacity.

import Definitions.hex_a1.hex_71.Def_AdaptiveRefresh_Main_OnlineMachine

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main
namespace AdaptiveRefresh.Main.RAMImplementation

/-- Relocate the branch addresses of a finite arithmetic block. Memory and
register addresses stay in the common RAM address space. -/
def relocateArithmetic (offset : ℕ) : ArithmeticInstruction → ArithmeticInstruction
  | .natBranch x y yes no => .natBranch x y (offset + yes) (offset + no)
  | .realBranch x y yes no => .realBranch x y (offset + yes) (offset + no)
  | .jump t => .jump (offset + t)
  | ins => ins

/-- Build the inverse of the packed edge-ID table and record the first
unused address above it. Arbitrarily large edge IDs require no padding loop. -/
def idDirectoryCode : List ArithmeticInstruction :=
  [.natBranch 112 150 10 1, .natAdd 152 107 150, .natLoad 152 152,
   .natAdd 152 119 152, .natAdd 150 150 133, .natStore 152 150,
   .natAdd 152 152 133, .natBranch 152 151 0 8, .natAdd 151 152 0, .jump 0]

def directorySetup : List ArithmeticInstruction :=
  [.natConst 133 1,.natAdd 119 111 111,.natAdd 119 119 110,.natAdd 119 119 100,
   .natAdd 119 119 133,.natAdd 151 119 0,.natConst 150 0]

def placedArithBlock (beforeCode code suffix : List ArithmeticInstruction) :
    List ArithmeticInstruction :=
  beforeCode ++ code.map (relocateArithmetic beforeCode.length) ++ suffix

def sampledDirectoryCode : List ArithmeticInstruction :=
  placedArithBlock directorySetup idDirectoryCode []

def placedOnlineBlock (beforeCode : OnlineProgram) (code : List ArithmeticInstruction)
    (suffix : OnlineProgram) : OnlineProgram :=
  beforeCode ++ code.map (OnlineInstruction.core ∘ relocateArithmetic beforeCode.length) ++ suffix

/-- The initial scan reads one tape cell for each input edge. Register 131
in the real register file holds the inclusion probability. -/
def initialCoinHead : OnlineProgram := [.uniform 34, .core (.realBranch 131 34 67 2)]

def insertLoadCode : List ArithmeticInstruction :=
  [ .natConst 24 1,
    .natLoad 21 0,
    .natAdd 26 0 107,
    .natAdd 26 26 20,
    .natLoad 27 26,
    .natAdd 26 0 108,
    .natAdd 26 26 20,
    .natLoad 22 26,
    .natAdd 26 0 109,
    .natAdd 26 26 20,
    .natLoad 23 26 ]

def insertWriteOutCode : List ArithmeticInstruction :=
  [ .natAdd 28 21 24,
    .natAdd 29 21 21,
    .natAdd 29 29 21,
    .natAdd 29 29 24,
    .natAdd 30 0 101,
    .natAdd 30 30 21,
    .natAdd 31 0 102,
    .natAdd 31 31 20,
    .natStore 0 28,
    .natStore 30 20,
    .natStore 31 28,
    .realStore 21 20,
    .natStore 29 27,
    .natAdd 29 29 24,
    .natStore 29 22,
    .natAdd 29 29 24,
    .natStore 29 23 ]

def insertDegLinkCode : List ArithmeticInstruction :=
  [ .natAdd 26 0 103,
    .natAdd 28 26 22,
    .natLoad 29 28,
    .natAdd 30 26 23,
    .natLoad 31 30,
    .natAdd 32 29 24,
    .natStore 28 32,
    .natAdd 33 31 24,
    .natStore 30 33,
    .natAdd 25 0 104,
    .natAdd 90 25 22,
    .natAdd 91 0 105,
    .natAdd 92 0 106,
    .natAdd 93 20 20,
    .natAdd 93 93 24 ]

def insertMidCode : List ArithmeticInstruction :=
  [ .natAdd 90 25 23,
    .natAdd 93 93 24 ]

/-- Prepend half-edge `nr 93` (positive) to doubly-linked list at `headAddr = nr 90`,
with `nextBase = nr 91`, `prevBase = nr 92`, assuming `nr 0 = 0`. Exits at `pc = 10`. -/
def halfLinkKernel : List ArithmeticInstruction :=
  [ .natLoad 94 90,
    .natAdd 95 91 93,
    .natStore 95 94,
    .natAdd 96 92 93,
    .natStore 96 0,
    .natStore 90 93,
    .natBranch 94 0 10 7,
    .natAdd 96 92 94,
    .natStore 96 93,
    .jump 10 ]

def sampledInsertKernel : List ArithmeticInstruction :=
  insertLoadCode ++
  insertWriteOutCode.map (relocateArithmetic 11) ++
  insertDegLinkCode.map (relocateArithmetic 28) ++
  halfLinkKernel.map (relocateArithmetic 43) ++
  insertMidCode.map (relocateArithmetic 53) ++
  halfLinkKernel.map (relocateArithmetic 55)

def initialCoinBlock (tail : OnlineProgram) : OnlineProgram :=
  placedOnlineBlock initialCoinHead sampledInsertKernel tail

/-- Enter at 68 with the cursor in register 132 and one in register 133.
The insertion kernel preserves both. Exit at 71. -/
def initialScanTail (tail : OnlineProgram) : OnlineProgram :=
  [.core (.natAdd 132 132 133), .core (.natBranch 112 132 71 69),
   .core (.natAdd 20 132 0), .core (.jump 0)] ++ tail

def initialScanProgram (tail : OnlineProgram) := initialCoinBlock (initialScanTail tail)

namespace OnlinePlacement

def relocateOnline (off : ℕ) : OnlineInstruction → OnlineInstruction
  | .core i => .core (relocateArithmetic off i)
  | ins => ins

end OnlinePlacement

/-- After the rate calculation, branch to the exact handler at relative PC 5
or the sampled handler at relative PC 4. The sampler consumes the miss rate. -/
def rateDispatchKernel : List ArithmeticInstruction :=
  [.realConst 61 1, .realBranch 61 40 5 2, .realSub 40 61 40, .jump 4]

/-- Convert `nr 15` (`x < 2^(nr 13 + 1)`) into `rr 60 = (x : ℝ)` without touching memory,
using registers `15..19` and `rr 60, 64`. Exits at `pc = 17`. -/
def natToRealKernel : List ArithmeticInstruction :=
  [ .realConst 60 0,          -- 0
    .natConst 16 1,           -- 1
    .natAdd 17 13 0,          -- 2: i := depth
    .natConst 18 1,           -- 3: natPow := 1
    .realConst 64 1,          -- 4: realPow := 1
    .natAdd 19 17 0,          -- 5: j := i
    .natBranch 19 0 11 7,     -- 6: if j ≤ 0 goto 11 else 7
    .natAdd 18 18 18,         -- 7: natPow *= 2
    .realAdd 64 64 64,        -- 8: realPow *= 2
    .natSub 19 19 16,         -- 9: j -= 1
    .jump 6,                  -- 10
    .natBranch 18 15 12 14,   -- 11: if natPow ≤ x goto 12 else 14
    .natSub 15 15 18,         -- 12: x -= natPow
    .realAdd 60 60 64,        -- 13: acc += realPow
    .natBranch 17 0 17 15,    -- 14: if i ≤ 0 goto 17 else 15
    .natSub 17 17 16,         -- 15: i -= 1
    .jump 3 ]                 -- 16

/-- Compute `nr 16 = (nr 15).log2` and `rr 60 = ((nr 15).log2 : ℝ)` for `nr 15 = M ≥ 1`
without touching memory. Preserves `r < 16 ∨ 20 ≤ r`, `rr ≠ 60 ∧ rr ≠ 61`. Exits at `pc = 11`. -/
def log2Kernel : List ArithmeticInstruction :=
  [ .natConst 16 0,       -- 0: k := 0
    .realConst 60 0,      -- 1: kReal := 0
    .natConst 17 1,       -- 2: p := 1
    .natConst 18 1,       -- 3: one := 1
    .realConst 61 1,      -- 4: rOne := 1
    .natAdd 19 17 17,     -- 5: twoP := p + p
    .natBranch 19 15 7 11,-- 6: if 2*p ≤ M goto 7 else 11
    .natAdd 17 19 0,      -- 7: p := twoP
    .natAdd 16 16 18,     -- 8: k := k + 1
    .realAdd 60 60 61,    -- 9: kReal := kReal + 1
    .jump 5 ]             -- 10

def ratePreLog2Code : List ArithmeticInstruction :=
  [ .natAdd 14 15 0,        -- 0: save Δ
    .natConst 16 2,         -- 1
    .natBranch 16 111 3 5,  -- 2: if 2 ≤ m goto 3 else 5
    .natAdd 15 111 0,       -- 3: nr 15 := m
    .jump 6,                -- 4
    .natAdd 15 16 0 ]       -- 5: nr 15 := 2

def rateMidCode : List ArithmeticInstruction :=
  [ .realConst 61 1,        -- 0
    .realAdd 62 61 60,      -- 1: rr 62 := 1 + log2(max 2 m)
    .realMul 62 62 62,      -- 2: rr 62 := (1 + log2(max 2 m))^2
    .natAdd 15 14 0,        -- 3: restore Δ into nr 15
    .natAdd 13 16 0 ]       -- 4: depth := nr 16 = (max 2 m).log2

def ratePostCode (K : ℕ) : List ArithmeticInstruction :=
  [ .realConst 61 ((10 ^ 4 * K : ℕ) : ℚ), -- 0
    .realDiv 63 61 60,                    -- 1: 10^4 * K / Δ
    .realMul 61 45 45,                    -- 2: η * η
    .realDiv 63 63 61,                    -- 3: (10^4 * K / Δ) / (η * η)
    .realMul 63 63 62,                    -- 4: raw rate
    .realConst 61 1,                      -- 5
    .realBranch 61 63 7 9,                -- 6: if 1 ≤ raw goto 7 else 9
    .realDiv 40 61 61,                    -- 7: p := 1
    .jump 10,                             -- 8
    .realMul 40 63 61,                    -- 9: p := raw
    .realDiv 20 61 40 ]                   -- 10: p⁻¹ := 1 / p

/-- Compute `rr 40 = budgetSamplingRate K m η Δ` and `rr 20 = p⁻¹` from
`nr 0 = 0`, `nr 15 = Δ`, `nr 111 = m`, `rr 45 = η` (`1 ≤ Δ ≤ max 2 m`, `0 < η`).
Exits at `pc = 50`. -/
def budgetRateKernel (K : ℕ) : List ArithmeticInstruction :=
  ratePreLog2Code ++
  log2Kernel.map (relocateArithmetic 6) ++
  rateMidCode ++
  natToRealKernel.map (relocateArithmetic 22) ++
  (ratePostCode K).map (relocateArithmetic 39)

/-- The compiled probability calculation followed by the dispatch block. -/
def budgetRateDispatch (K : ℕ) : List ArithmeticInstruction :=
  placedArithBlock (budgetRateKernel K) rateDispatchKernel []

def maxDegKernel : List ArithmeticInstruction :=
  [ .natConst 13 0            -- 0: u := 0
  , .natConst 14 1            -- 1: one := 1
  , .natBranch 100 13 7 3     -- 2: loop1Head: if n ≤ u then 7 else 3
  , .natAdd 16 18 13          -- 3: nr 16 := scratchBase + u
  , .natStore 16 0            -- 4: nm[scratchBase + u] := 0
  , .natAdd 13 13 14          -- 5: u := u + 1
  , .jump 2                   -- 6: jump loop1Head
  , .natConst 13 0            -- 7: j := 0
  , .natBranch 112 13 23 9    -- 8: loop2Head: if G.length ≤ j then 23 else 9
  , .natAdd 16 108 13         -- 9: nr 16 := edgeUBase + j
  , .natLoad 16 16            -- 10: u := nm[edgeUBase + j]
  , .natAdd 16 18 16          -- 11: nr 16 := scratchBase + u
  , .natLoad 17 16            -- 12: deg := nm[scratchBase + u]
  , .natAdd 17 17 14          -- 13: deg := deg + 1
  , .natStore 16 17           -- 14: nm[scratchBase + u] := deg
  , .natAdd 16 109 13         -- 15: nr 16 := edgeVBase + j
  , .natLoad 16 16            -- 16: v := nm[edgeVBase + j]
  , .natAdd 16 18 16          -- 17: nr 16 := scratchBase + v
  , .natLoad 17 16            -- 18: deg := nm[scratchBase + v]
  , .natAdd 17 17 14          -- 19: deg := deg + 1
  , .natStore 16 17           -- 20: nm[scratchBase + v] := deg
  , .natAdd 13 13 14          -- 21: j := j + 1
  , .jump 8                   -- 22: jump loop2Head
  , .natConst 13 0            -- 23: u := 0
  , .natConst 15 0            -- 24: maxDeg := 0
  , .natBranch 100 13 32 26   -- 25: loop3Head: if n ≤ u then 32 else 26
  , .natAdd 16 18 13          -- 26: nr 16 := scratchBase + u
  , .natLoad 16 16            -- 27: deg := nm[scratchBase + u]
  , .natBranch 16 15 30 29    -- 28: if deg ≤ maxDeg then 30 else 29
  , .natAdd 15 16 0           -- 29: maxDeg := deg
  , .natAdd 13 13 14          -- 30: u := u + 1
  , .jump 25                  -- 31: jump loop3Head
  ]

/-- Execute the degree scan, then compute the sampling probability and branch.
The sampled exit is PC 86 and the exact exit is PC 87. -/
def degreeRateDispatch (K : ℕ) : List ArithmeticInstruction :=
  placedArithBlock maxDegKernel (budgetRateDispatch K) []

/-- Load the parameters used by both branches and reserve degree scratch space
above the dense edge and half-edge tables. Exit 10 is the nonempty branch. -/
def initInputHeader : OnlineProgram :=
  [.core (.natConst 13 1), .inputNat 100 0, .inputNat 111 13,
   .core (.natAdd 14 13 13), .inputNat 112 14, .inputReal 45 0,
   .core (.natAdd 18 111 111), .core (.natAdd 18 110 18),
   .core (.natAdd 18 18 13), .core (.natBranch 112 0 11 10)]

def initReadNMLCode : OnlineProgram :=
  [ .core (.natConst 10 0),
    .core (.natConst 11 1),
    .core (.natConst 12 2),
    .inputNat 100 10,
    .inputNat 111 11,
    .inputNat 112 12 ]

def initBasesArith : List ArithmeticInstruction :=
  [ .natAdd 13 111 111,
    .natAdd 13 13 111,
    .natAdd 101 13 11,
    .natAdd 102 101 111,
    .natAdd 103 102 111,
    .natAdd 104 103 100,
    .natAdd 105 104 100,
    .natAdd 14 111 111,
    .natAdd 14 14 11,
    .natAdd 106 105 14,
    .natAdd 107 106 14,
    .natAdd 108 107 111,
    .natAdd 109 108 111,
    .natAdd 110 109 111,
    .natConst 13 0,
    .natConst 14 3 ]

def initReadEdgeCode : OnlineProgram :=
  [ .inputNat 15 14,
    .core (.natAdd 14 14 11),
    .inputNat 16 14,
    .core (.natAdd 14 14 11),
    .inputNat 17 14,
    .core (.natAdd 14 14 11) ]

def initLoopStoreArith : List ArithmeticInstruction :=
  [ .natAdd 18 107 13,
    .natStore 18 15,
    .natAdd 18 108 13,
    .natStore 18 16,
    .natAdd 18 109 13,
    .natStore 18 17,
    .natAdd 18 13 13,
    .natAdd 18 18 11,
    .natAdd 19 110 18,
    .natStore 19 13,
    .natAdd 19 19 11,
    .natStore 19 13,
    .natAdd 13 13 11 ]

def sampledInitKernel : OnlineProgram :=
  initReadNMLCode ++
  initBasesArith.map (OnlineInstruction.core ∘ relocateArithmetic 6) ++
  [.core (.natBranch 112 13 43 23)] ++
  initReadEdgeCode ++
  initLoopStoreArith.map (OnlineInstruction.core ∘ relocateArithmetic 29) ++
  [.core (.jump 22)]

/-- Set up packed edge tables, read the input parameters, then reach one of
two adjacent jump slots in the continuation. -/
def initEntry (tail : OnlineProgram) : OnlineProgram :=
  sampledInitKernel ++ initInputHeader.map (OnlinePlacement.relocateOnline 43) ++ tail

def initDispatchPrefix : OnlineProgram :=
  initEntry [.core (.jump 55),.core (.jump 142)]

/-- The two handler slots start at 141 (sample) and 142 (exact).
The empty graph bypasses the degree and rate calculation. -/
def initDispatchProgram (K : ℕ) (tail : OnlineProgram) : OnlineProgram :=
  placedOnlineBlock initDispatchPrefix (degreeRateDispatch K) tail

/-- If the input already has at most one edge per vertex on average
(|G| ≤ n), full storage fits the output budget for every deletion prefix. -/
def exactOrSampleSlots : OnlineProgram :=
  [.core (.natBranch 112 100 143 201), .core (.jump 143)]

def exactEntryPrefix (K : ℕ) : OnlineProgram :=
  initDispatchProgram K exactOrSampleSlots

def scanSetup : OnlineProgram :=
  [.core (.natConst 132 0), .core (.natConst 133 1), .core (.realConst 131 1),
   .core (.realSub 131 131 40), .core (.jump 274)]

/-- Registers 0 and 1 hold 0 and 1. Register 2 holds the dictionary base
and register 3 holds the legal deletion's edge identity. The dictionary
stores 1-based output positions. Read the entire last record before stores. -/
def exactDeleteKernel : List ArithmeticInstruction :=
  [ .natLoad 4 0,
    .natSub 5 4 1,
    .natAdd 6 2 3,
    .natLoad 7 6,
    .natSub 8 7 1,
    .natAdd 9 5 5,
    .natAdd 9 9 5,
    .natAdd 9 9 1,
    .natAdd 10 8 8,
    .natAdd 10 10 8,
    .natAdd 10 10 1,
    .natAdd 11 9 1,
    .natAdd 12 11 1,
    .natAdd 13 10 1,
    .natAdd 14 13 1,
    .natLoad 15 9,
    .natLoad 16 11,
    .natLoad 17 12,
    .natAdd 18 2 15,
    .natStore 10 15,
    .natStore 13 16,
    .natStore 14 17,
    .natStore 18 7,
    .natStore 0 5 ]

def exactStorageInit : OnlineProgram :=
  [ .core (.natConst 1 1),
    .core (.natConst 31 2),
    .inputNat 4 31,
    .core (.natStore 0 4),
    .core (.natAdd 2 4 4),
    .core (.natAdd 2 2 4),
    .core (.natAdd 2 2 1),
    .core (.natConst 20 0),
    .core (.natConst 21 1) ]

def exactStorageCopyEdge : OnlineProgram :=
  [ .core (.natAdd 22 20 20),          -- 2i
    .core (.natAdd 22 22 20),          -- 3i
    .core (.natAdd 23 22 1),           -- output start, 3i+1
    .core (.natAdd 22 23 31),          -- input start, 3i+3
    .inputNat 24 22,
    .core (.natStore 23 24),
    .core (.natAdd 25 2 24),
    .core (.natStore 25 21),
    .core (.natAdd 22 22 1),
    .core (.natAdd 23 23 1),
    .inputNat 24 22,
    .core (.natStore 23 24),
    .core (.natAdd 22 22 1),
    .core (.natAdd 23 23 1),
    .inputNat 24 22,
    .core (.natStore 23 24),
    .core (.realConst 1 1),
    .core (.realStore 20 1),
    .core (.natAdd 20 20 1),
    .core (.natAdd 21 21 1) ]

def exactStorageYieldAddress : ℕ := exactStorageInit.length + 1 + exactStorageCopyEdge.length + 1

/-- Exact storage for the clipped branch. The update moves the last edge into
the deleted slot, retaining a packed output and a direct-address index. -/
def exactStorageOnlineProgram : OnlineProgram :=
  exactStorageInit ++
    [.core (.natBranch 21 4 (exactStorageInit.length + 1) exactStorageYieldAddress)] ++
    exactStorageCopyEdge ++ [.core (.jump exactStorageInit.length)] ++
    [.yield, .updateNat 3 1] ++ exactDeleteKernel.map OnlineInstruction.core ++
    [.core (.jump exactStorageYieldAddress)]

def scanPrefix (K : ℕ) : OnlineProgram :=
  exactEntryPrefix K ++ exactStorageOnlineProgram.map (OnlinePlacement.relocateOnline 143) ++ scanSetup

/-- Sampled initialization and an arbitrary continuation at absolute PC 277. -/
def sampledScanFront (K : ℕ) (suffix : OnlineProgram) : OnlineProgram :=
  scanPrefix K ++ (initialScanProgram []).map (OnlinePlacement.relocateOnline 206) ++ suffix

/-- The continuation starts at 294 with packed sampled output and an
inverse directory for arbitrary edge IDs. -/
def indexedScanFront (K : ℕ) (tail : OnlineProgram) : OnlineProgram :=
  sampledScanFront K (sampledDirectoryCode.map (OnlineInstruction.core ∘ relocateArithmetic 277) ++ tail)

end AdaptiveRefresh.Main.RAMImplementation


