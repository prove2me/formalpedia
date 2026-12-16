-- Prove2me | Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
-- name    : XYSortInterfaces
-- status  : Definition
-- author  : @orz
-- created : 2026-12-16T09:48:01.293914+00:00
-- url     : https://prove2.me/theorems/5fc9f61e-2633-579e-a861-c46bad2a8ba9
-- title:
--   Input, output and memory specifications for the $X+Y$ subroutines
-- statement:
--   Shared definitions for the intermediate algorithms of the $X+Y$ sorting proof.
--
--   1. For the sample and search stages, a finite random tape supplies keys and query destinations, while the catalog contains the data for computing ranks.
--   2. For the reduction to smaller systems, the forest and the gap layout identify which pivots, rows and columns are present in memory.
--   3. For numerical operations, each grid specifies the location and width of every signed entry. Bounds on the occupied intervals determine which earlier data must survive the operation.
--
--   If $s$ is the initial state and $z$ the final state, a frame for a writable address set $I$ expresses the condition
--
--   $$
--   z.\mathrm{mem}(j)=s.\mathrm{mem}(j)\qquad(j\notin I).
--   $$
--
--   The component theorems use these interfaces to compose their time bounds and correctness guarantees.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 4–22, Sections 3–6 and Appendix A. These definitions record the representation and execution conditions of the intermediate algorithms.

import Definitions.hex_3e.hex_05.Def_XYSortCore

namespace XYSort.RAM.Gap.Propose
open Signed
theorem enc_val {n : ℕ} (v : Vertex n) : (enc n v).val =
    ((if v.2.1 then n else 0) + v.2.2.val) + (if v.1 then 2*n else 0) := rfl
end XYSort.RAM.Gap.Propose

-- Solutions.WordSample
section
namespace XYSort
open Finset
namespace WordDraw
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable (k : ι → ℕ) (hk : ∀ i, 0 < k i)
def draw (w : ι → Fin B) (i : ι) : Fin (k i) := ⟨(w i).val % k i, Nat.mod_lt _ (hk i)⟩

end WordDraw
def wordSample {m B : ℕ} (k : ℕ) [NeZero k] (w : Fin m → Fin B) : Fin m → Fin k :=
  WordDraw.draw (fun _ => k) (fun _ => NeZero.pos k) w

end XYSort
end

-- Solutions.TapePrefix
section
namespace XYSort
open Finset
/-- Restrict a tape to its first m coordinates. -/
def tapePrefix {B m t : ℕ} (h : m ≤ t) (w : Fin t → Fin B) : Fin m → Fin B :=
  fun i => w (Fin.castLE h i)

end XYSort
end

-- Solutions.Runtime
section
namespace XYSort
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
theorem radix_pos (m : ℕ) : 0 < radix P m := by
  unfold radix
  positivity

end XYSort
end

-- Solutions.Word
section
namespace XYSort
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
def fits (B : ℕ) (s : State) : Prop :=
  (∀ i, s.reg i < B) ∧ (∀ i, s.mem i < B) ∧ (∀ i ≥ B, s.mem i = 0)

theorem input_fits : n < radix P n := by
  apply Nat.lt_pow_of_log_lt (by decide : 1 < 2)
  have h : Nat.log 2 n ≤ Nat.log 2 (n+1) := Nat.log_mono_right (b := 2) (Nat.le_succ n)
  rw [Nat.succ_mul]
  omega

theorem step_fits (s : State) (h : fits (radix P n) s) (w : Fin (radix P n)) :
    fits (radix P n) (step P X Y s w) := by
  have hw : ∀ d v : ℕ, fits (radix P n)
      ⟨s.pc+1, fun i => if i = d then v % radix P n else s.reg i, s.mem⟩ := by
    intro d v
    refine ⟨fun i => ?_, h.2⟩
    dsimp
    split
    · exact Nat.mod_lt _ (radix_pos P n)
    · exact h.1 i
  unfold step
  dsimp only
  cases instruction P s with
  | store a x =>
    refine ⟨h.1, fun i => ?_, fun i hi => ?_⟩
    · dsimp; split
      · exact h.1 x
      · exact h.2.1 i
    · simp [ne_of_gt (lt_of_lt_of_le (h.1 a) hi), h.2.2 i hi]
  | halt => exact h
  | branchLE x y l => exact h
  | _ => exact hw _ _

theorem run_fits (tape : ℕ → Fin (radix P n)) (t : ℕ) :
    fits (radix P n) (run P X Y tape t) := by
  induction t with
  | zero =>
    refine ⟨fun i => ?_, fun _ => radix_pos P n, fun _ _ => rfl⟩
    simp only [run, start]; split
    · exact input_fits P
    · exact radix_pos P n
  | succ t ih => exact step_fits P X Y _ ih _

end XYSort
end

-- Solutions.FiniteTape
section
namespace XYSort
open Finset
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
def padWords {t : ℕ} (w : Words P n t) (i : ℕ) : Fin (radix P n) :=
  if h : i < t then w ⟨i,h⟩ else ⟨0,radix_pos P n⟩

end XYSort
end

-- Solutions.Structured
section
namespace XYSort.RAM
namespace Cmd
end Cmd
/-- A code segment occupying exactly the indicated addresses in P. -/
def Segment (P : Program) (pc : ℕ) (L : List Instr) : Prop :=
  ∀ i op, L[i]? = some op → P.code[pc+i]? = some op

namespace Segment
end Segment
end XYSort.RAM
end

-- Solutions.KeyArray
section
namespace XYSort.RAM
open Finset
def keyTime (n : ℕ) := 5*n^2+5

end XYSort.RAM
end

-- Solutions.RandomSubset
section
namespace XYSort
open Finset
variable {V : Type} [Fintype V] {B s : ℕ}
/-- Select the cells with fewer than s strictly smaller words. -/
def firstWords (s : ℕ) (w : V → Fin B) : Finset V :=
  univ.filter fun v => (univ.filter fun u => w u < w v).card < s

end XYSort
end

-- Solutions.ConcreteQueries
section
namespace XYSort
open Finset
variable {Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y] [Nonempty Y]
/-- The quotient selects the scale, and the remainder provides the offset. -/
def decodeQueries (b : ℕ) {B m : ℕ} (w : Fin m → Fin B) : Fin m → Query b :=
  fun i => finProdFinEquiv.symm (wordSample ((b+1)*2^b) w i)

end XYSort
end

-- Solutions.MergeInterface
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Apart (u l v k : ℕ) := u+l ≤ v ∨ v+k ≤ u

def Stable (s z : Data) (m : ℕ) : Prop :=
  ∀ j, j < 2 ∨ j = 9 ∨ m < j → z.reg j = s.reg j

end XYSort.RAM.MS
end

-- Solutions.Carry
section
namespace XYSort.Carry
open Finset
def suffix (s a : ℕ) := a % 2^s

def complement (D b : ℕ) := 2^D - 1 - b

variable {I : Type} [Fintype I]
variable {n : ℕ}
/-- Residue at the boundary with k blocks below it. -/
def stored (ℓ q a k : ℕ) := a / 2^(k*ℓ) % q

end XYSort.Carry
end

-- Solutions.WordTable
section
namespace XYSort.RAM.WT
open Carry MS
def Digits (s : Data) (a m w t : ℕ) (x : ℕ → ℕ) :=
  ∀ k < t, ∀ j < m, s.mem (a+k*m+j) = block w k (x j)

def Residues (s : Data) (b m w t q : ℕ) (x : ℕ → ℕ) :=
  ∀ k ≤ t, ∀ j < m, s.mem (b+k*m+j) = stored w q (x j) k

def Index (s : Data) (r : ℕ) (xs : List ℕ) :=
  ∀ j (hj : j < xs.length), s.mem (r+xs[j]) = j

def Ordered (w k : ℕ) (x : ℕ → ℕ) (xs : List ℕ) :=
  xs.Pairwise (fun i j => suffix (k*w) (x i) < suffix (k*w) (x j) ∨
    suffix (k*w) (x i) = suffix (k*w) (x j) ∧ i < j)

def Ranks (s : Data) (r m w t : ℕ) (x : ℕ → ℕ) :=
  ∀ k ≤ t, ∃ xs : List ℕ, xs.Perm (List.range m) ∧ Ordered w k x xs ∧ Index s (r+k*m) xs

end XYSort.RAM.WT
end

-- Solutions.ResidueMachine
section
namespace XYSort.RAM.WT
open MS Carry
def resClearBody : List Prim :=
  [.bin 3 .mul 27 24, .bin 3 .add 23 3, .bin 3 .add 3 2, .store 3 9]

def resBody : List Prim :=
  [.bin 3 .add 22 2, .load 3 3, .bin 4 .add 23 2, .bin 5 .add 4 24, .load 5 5,
   .bin 5 .mul 5 25, .bin 5 .add 5 3, .bin 5 .rem 5 26, .store 4 5]

def resCmd : Cmd :=
  .seq (Count.descend 24 (straight resClearBody))
    (.seq (.bin 3 .mul 27 24) (Count.descend 3 (straight resBody)))

end XYSort.RAM.WT
end

-- Solutions.InverseOrder
section
namespace XYSort.RAM.WT
open MS
def invSetup : List Prim := [.const 2 0, .bin 3 .sub 24 1]

def invStep : List Prim :=
  [.bin 4 .add 22 2,.load 5 4,.bin 6 .add 29 5,.store 6 2]

def invCmd : Cmd := .seq (straight invSetup) (rangeLoop 2 3 1 (straight invStep))

end XYSort.RAM.WT
end

-- Solutions.RankInit
section
namespace XYSort.RAM.WT
open MS
def rankSetup : List Prim :=
  [.const 6 0, .bin 7 .sub 24 1, .bin 28 .add 22 24, .bin 23 .add 28 24,
   .const 27 1, .const 31 1]

def rankFill : List Prim := [.bin 8 .add 22 6, .store 8 6]

def rankInit : Cmd := .seq (straight rankSetup) (rangeLoop 6 7 1 (straight rankFill))

end XYSort.RAM.WT
end

-- Solutions.SuffixMachine
section
namespace XYSort.RAM.WT
open Carry MS
def rankAdvance : List Prim :=
  [.bin 2 .add 22 9, .bin 22 .add 28 9, .bin 28 .add 2 9,
   .bin 26 .add 26 24, .bin 29 .add 29 24]

def rankBody (inverse : Cmd) : Cmd :=
  .seq (Count.digitCmd Count.scatterCmd) (.seq (straight rankAdvance) inverse)

variable {n a m w t r h i A B d K e j : ℕ} {s u v : Data} {x : ℕ → ℕ}
def rankCmd (inverse : Cmd) : Cmd :=
  .seq rankInit (.seq inverse (rangeLoop 31 30 1 (rankBody inverse)))

end XYSort.RAM.WT
end

-- Solutions.BuildTables
section
namespace XYSort.RAM.WT
open MS
def tableSetup : List Prim :=
  [.bin 22 .add 33 9, .bin 24 .add 37 9, .bin 26 .add 35 9,
   .bin 29 .add 34 9, .bin 30 .add 36 9]

def tableCmd : Cmd :=
  .seq resCmd (.seq (straight tableSetup) (rankCmd invCmd))

end XYSort.RAM.WT
end

-- Solutions.ComplementTable
section
namespace XYSort.RAM.WT
open Carry MS
def augment (n w t : ℕ) (x : ℕ → ℕ) (j : ℕ) :=
  if j < 2*n then x j else Carry.complement (t*w) (x (j-n))

def augmentSetup : List Prim :=
  [.const 2 0, .bin 3 .mul 27 0, .bin 3 .sub 3 1, .bin 4 .sub 25 1]

def augmentStep : List Prim :=
  [.bin 5 .div 2 0, .bin 6 .rem 2 0, .bin 7 .mul 5 24,
   .bin 8 .add 22 7, .bin 10 .add 8 0, .bin 11 .add 10 6,
   .load 12 11, .bin 13 .sub 4 12, .bin 14 .add 11 0, .store 14 13]

def augmentCmd : Cmd :=
  .seq (straight augmentSetup) (rangeLoop 2 3 1 (straight augmentStep))

end XYSort.RAM.WT
end

-- Solutions.BoundaryRead
section
namespace XYSort.RAM.WT
def boundaryRead : List Prim :=
  [.bin 2 .div 28 25, .bin 3 .mul 2 24, .bin 4 .add 30 3,
   .bin 5 .add 4 27, .bin 6 .add 29 0, .bin 7 .add 4 6, .load 8 5, .load 10 7]

def boundaryCmd : Cmd :=
  .seq (straight boundaryRead) (.ifLE 8 10 (.const 31 0) (.const 31 1))

end XYSort.RAM.WT
end

-- Solutions.OneResidue
section
namespace XYSort.RAM.WT
open Carry
def readList : List Prim :=
  [.bin 5 .div 28 25, .bin 6 .rem 28 25,
   .bin 7 .mul 5 24, .bin 8 .add 22 7, .bin 10 .add 8 27,
   .bin 11 .add 5 1, .bin 11 .mul 11 24, .bin 11 .add 23 11, .bin 11 .add 11 27,
   .load 12 11, .load 13 10,
   .bin 14 .shl 1 6, .bin 15 .sub 25 6, .bin 16 .shl 1 15,
   .bin 17 .div 13 14, .bin 18 .mul 12 16, .bin 19 .add 18 17,
   .const 20 2, .bin 2 .rem 19 26, .bin 3 .rem 17 20, .bin 4 .rem 13 14]

def readCmd : Cmd := straight readList

end XYSort.RAM.WT
end

-- Solutions.FinishCarry
section
namespace XYSort.RAM.WT
open Carry
def finishList : List Prim :=
  [.bin 5 .rem 28 25, .bin 5 .shl 1 5,
   .bin 6 .add 34 4, .bin 6 .add 6 31, .bin 6 .div 6 5,
   .bin 2 .add 32 2, .bin 2 .add 2 6, .bin 2 .rem 2 26,
   .const 7 2, .bin 3 .add 33 3, .bin 3 .add 3 6, .bin 3 .rem 3 7]

def finishCmd : Cmd := straight finishList

end XYSort.RAM.WT
end

-- Solutions.SumRead
section
namespace XYSort.RAM.WT
open Carry MS
def saveList : List Prim :=
  [.bin 32 .add 2 9, .bin 33 .add 3 9, .bin 34 .add 4 9, .bin 27 .add 29 9]

def sumCmd : Cmd :=
  .seq boundaryCmd (.seq readCmd (.seq (straight saveList) (.seq readCmd finishCmd)))

def Tables (s : Data) (n a b r w t q : ℕ) (x : ℕ → ℕ) :=
  Digits s a (3*n) w t x ∧ Residues s b (3*n) w t q x ∧ Ranks s r (3*n) w t x ∧
  (∀ j < n, x (2*n+j) = complement (t*w) (x (n+j))) ∧ (∀ j < n, x (n+j) < 2^(t*w))

end XYSort.RAM.WT
end

-- Solutions.IndexBuild
section
namespace XYSort.RAM.WT
open Carry MS
def resAddr (n a t : ℕ) := a+t*(3*n)

def rankAddr (n a t : ℕ) := resAddr n a t + (t+1)*(3*n)

def workAddr (n a t : ℕ) := rankAddr n a t + (t+1)*(3*n)

def after (n a w t : ℕ) := workAddr n a t + 2*(3*n) + 2^w

def Built (s : Data) (n a w t q : ℕ) (x : ℕ → ℕ) :=
  Tables s n a (resAddr n a t) (rankAddr n a t) w t q (augment n w t x)

def indexSetup (src : ℕ) : List Prim :=
  [.bin 22 .add src 9, .const 24 3, .bin 24 .mul 24 0, .bin 25 .shl 1 45,
   .bin 26 .add 46 9, .bin 27 .add 44 9,
   .bin 35 .add 22 9, .bin 36 .add 27 9, .bin 37 .add 24 9,
   .bin 2 .mul 27 24, .bin 23 .add 22 2, .bin 2 .add 27 1,
   .bin 2 .mul 2 24, .bin 34 .add 23 2, .bin 33 .add 34 2]

def indexCmd (src : ℕ) := Cmd.seq (straight (indexSetup src)) (.seq augmentCmd tableCmd)

end XYSort.RAM.WT
end

-- Solutions.TwoArrays
section
namespace XYSort.RAM
def arrayTime (n : ℕ) := keyTime n + (1+(5*n^2+2))

end XYSort.RAM
end

-- Solutions.RawArrays
section
namespace XYSort.RAM
open Finset
variable {n t : ℕ} (P : Program) (X Y : Fin n → ℝ)
noncomputable def arrayWord (w : Words P n t) (j : ℕ) : Fin (radix P n) :=
  ⟨(run P X Y (padWords P w) (arrayTime n)).mem j,(run_fits P X Y _ _).2.1 j⟩

noncomputable def selectionKeys (w : Words P n t) (p : Cell n) :=
  arrayWord P X Y w (1+(indexCell n p).val)

noncomputable def queryWords (w : Words P n t) (i : Fin (sampleLength n)) :=
  arrayWord P X Y w (1+n^2+i.val)

end XYSort.RAM
end

-- Solutions.DecodeLoop
section
namespace XYSort.RAM
def decodeTime (n : ℕ) := 19*n^2+8

end XYSort.RAM
end

-- Solutions.ScaleSetup
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
def scaleTime (n : ℕ) := 2 + (logTime (2*n) + (7 + logTime (sampleLength n)))

end XYSort.RAM
end

-- Solutions.IndexLayout
section
namespace XYSort.RAM.WT
open MS
def layoutSizes : List Prim :=
  [.const 1 1, .const 9 0, .bin 45 .add 5 9,
   .const 2 120000000, .bin 2 .mul 2 0, .const 3 6, .bin 44 .add 2 3,
   .bin 47 .mul 2 45, .const 3 5, .bin 47 .add 47 3]

def layoutSpace : List Prim :=
  [.const 2 3, .bin 2 .mul 2 0,
   .bin 3 .mul 44 2, .bin 48 .add 43 3,
   .bin 3 .add 44 1, .bin 3 .mul 3 2, .bin 48 .add 48 3, .bin 48 .add 48 3,
   .const 3 2, .bin 3 .mul 3 2, .bin 48 .add 48 3,
   .bin 3 .shl 1 45, .bin 48 .add 48 3, .bin 49 .add 48 44]

def layoutCmd : Cmd :=
  .seq (straight scaleInit) (.seq logSetup (.seq (straight layoutSizes) (straight layoutSpace)))

end XYSort.RAM.WT
end

-- Solutions.ShiftMachine
section
namespace XYSort.RAM.WT
open Carry MS
def shiftRead : List Prim :=
  [.bin 7 .mul 4 24, .bin 7 .add 7 2, .bin 8 .add 22 7, .bin 10 .add 23 7,
   .bin 11 .add 29 4, .load 11 11, .load 12 8, .bin 8 .add 8 0, .load 8 8]

def shiftWrite : List Prim :=
  [.bin 12 .add 12 11, .bin 12 .add 12 6, .bin 6 .div 12 25, .bin 12 .rem 12 25,
   .store 10 12, .bin 10 .add 10 0, .store 10 8]

def shiftCell : Cmd := .seq (straight shiftRead) (straight shiftWrite)

def shiftInit : List Prim := [.const 2 0, .bin 3 .sub 0 1, .bin 5 .sub 27 1]

def shiftColumn : Cmd :=
  .seq (straight [.const 4 0, .const 6 0]) (rangeLoop 4 5 1 shiftCell)

def shiftCmd : Cmd := .seq (straight shiftInit) (rangeLoop 2 3 1 shiftColumn)

end XYSort.RAM.WT
end

-- Solutions.ThirdArray
section
namespace XYSort.RAM.WT
open Carry MS
def thirdSetup : List Prim :=
  [.const 2 0, .bin 3 .sub 27 1, .bin 4 .div 30 31, .const 5 2, .const 6 3]

def thirdExponent : Cmd :=
  .ifLE 2 4 (straight [.bin 7 .mul 2 31, .bin 7 .sub 30 7]) (.const 7 0)

def thirdReduce : Cmd :=
  .ifLE 31 7 (straight [.bin 7 .sub 7 31, .bin 7 .rem 7 5, .bin 7 .add 7 31]) .skip

def thirdWrite : List Prim :=
  [.bin 8 .shl 1 7, .bin 10 .div 8 6, .bin 11 .add 29 2, .store 11 10]

def thirdStep : Cmd := .seq thirdExponent (.seq thirdReduce (straight thirdWrite))

def thirdCmd : Cmd := .seq (straight thirdSetup) (rangeLoop 2 3 1 thirdStep)

end XYSort.RAM.WT
end

-- Solutions.MakeShift
section
namespace XYSort.RAM.WT
open MS
def makeShiftSetup : List Prim :=
  [.bin 22 .add 43 9, .bin 23 .add 49 9, .const 24 3, .bin 24 .mul 24 0,
   .bin 25 .shl 1 45, .bin 27 .add 44 9, .bin 29 .add 48 9,
   .bin 30 .add 47 9, .bin 31 .add 45 9]

def makeShiftCmd : Cmd := .seq (straight makeShiftSetup) (.seq thirdCmd shiftCmd)

end XYSort.RAM.WT
end

-- Solutions.DualBuild
section
namespace XYSort.RAM.WT
open MS
def shiftRows (n D : ℕ) (x : ℕ → ℕ) (j : ℕ) :=
  if j < n then x j + thirdShift D else x j

def dualCmd := Cmd.seq (indexCmd 43) (.seq makeShiftCmd (indexCmd 49))

def second (n a : ℕ) := after n a (ell n) (blocks n) + blocks n

end XYSort.RAM.WT
end

-- Solutions.ModelIndex
section
namespace XYSort.RAM.WT
open MS
def modelCmd := Cmd.seq layoutCmd dualCmd

end XYSort.RAM.WT
end

-- Solutions.PrimeFill
section
namespace XYSort.RAM.WT
def primeFillInit : List Prim :=
  [.bin 2 .add 50 9, .const 3 40, .bin 3 .mul 3 0, .bin 3 .add 2 3, .bin 3 .sub 3 1]

def primeFillBody : Cmd :=
  .seq (.random 4) (.seq (.store 2 4) (.bin 2 .add 2 1))

def primeFill : Cmd :=
  .seq (straight primeFillInit) (.whileLE 2 3 primeFillBody)

end XYSort.RAM.WT
end

-- Solutions.SchurPrecision
section
namespace XYSort.Schur
noncomputable section
def K (Λ : ℝ) := 64*Λ^8

def gamma (d b : ℕ) := (d:ℝ) / 2^b

def budget (Λ γ : ℝ) (r : ℕ) := (3*K Λ)^r * γ

/-- The invariant used by every level. It is uniform over the depths
and all smaller matrix orders occurring in the recursion. -/
structure Safe (Λ γ : ℝ) (a g : ℕ) : Prop where
  one : 1 ≤ Λ
  nonneg : 0 ≤ γ
  cap : budget Λ γ g ≤ 1/(2^(a+4)*Λ^4)

end
end XYSort.Schur
end

-- Solutions.LightReduction
section
namespace XYSort
open Finset Filter Signed Blocks
namespace Family
variable {n M : ℕ} {P Q : Fin M → IndexPair n} {D : Family M}
/-- Directions of all retained comparisons. The row condition records
which individual comparisons the reconstructed lists must preserve. -/
def Output (D : Family M) (P Q : Fin M → IndexPair n) (x : D.Assignment) :=
  ∃ A B : Fin n → ℤ, (∀ j, 0 ≤ A j ∧ 0 ≤ B j) ∧ Function.Injective (val A B) ∧
    (∀ i j, j ∉ D.errors x i → sumRank A B (Q (D.row i j)) < sumRank A B (P (D.row i j))) ∧
    (univ.filter fun t => ¬ sumRank A B (Q t) < sumRank A B (P t)).card ≤ lossLimit n M

def Solves (D : Family M) (P Q : Fin M → IndexPair n) : Prop :=
  D.Reduces P Q ∧
  (∀ y : D.Tape n, ∃ x : D.Assignment, D.meets n x y) ∧
  ∃ bad : Finset (D.Tape n), (bad.card : ℝ) / Fintype.card (D.Tape n) ≤ 1/(n:ℝ)^8 ∧
    ∀ y ∉ bad, ∀ x, D.meets n x y → D.Output P Q x

end Family
end XYSort
end

-- Solutions.ProductModulus
section
namespace XYSort
open Finset Filter
variable {D d n q : ℕ}
namespace PrefixHash
variable {P : Finset ℕ}
def ExactPrefixes (v : Cell n → ℕ) (D q : ℕ) : Prop :=
  ∀ (b : Bool) (t : ℕ), t ≤ D → ∀ p p',
    representedPrefix D b t (v p) % q = representedPrefix D b t (v p') % q ↔
    representedPrefix D b t (v p) = representedPrefix D b t (v p')

end PrefixHash
open PrefixHash
namespace Trie
/-- Preserve the depth and endpoint and reduce just the prefix. -/
def reduceRecord (q : ℕ) (e : Record) : Record := ((e.1.1,e.1.2 % q),e.2)

end Trie
end XYSort
end

-- Solutions.PrimeChoice
section
namespace XYSort.RAM.WT
open Finset
def primeIndices {n B : ℕ} (W : Fin n → Fin B) : Finset (Fin n) :=
  univ.filter fun i => (W i).val < (B-1)/n^2*n^2 ∧ (W i).val % n^2 ∈ PrefixHash.primes n

def primeChoice {n B : ℕ} (W : Fin n → Fin B) : ℕ :=
  if h : (primeIndices W).Nonempty then (W ((primeIndices W).max' h)).val % n^2 else 1

end XYSort.RAM.WT
end

-- Solutions.PrimeTest
section
namespace XYSort.RAM.WT
def divisorCalc : List Prim :=
  [.bin 5 .rem 22 3, .bin 3 .add 3 1, .bin 4 .mul 3 3]

def divisorStep : Cmd :=
  .seq (straight divisorCalc) (.ifLE 5 9 (.const 2 0) .skip)

def divisorLoop : Cmd := .whileLE 4 22 divisorStep

def primeInit : List Prim :=
  [.const 2 1, .const 3 2, .const 4 4, .bin 5 .mul 0 0, .bin 5 .mul 5 0,
   .bin 5 .div 5 22]

def primeCmd : Cmd :=
  .ifLE 0 22 (.seq (straight primeInit) (.ifLE 22 5 divisorLoop (.const 2 0))) (.const 2 0)

section
end
end XYSort.RAM.WT
end

-- Solutions.PrimeSelect
section
namespace XYSort.RAM.WT
open Finset MS
variable {n B : ℕ}
def selectSetup : List Prim :=
  [.const 24 1, .const 25 0, .bin 26 .sub 0 1, .bin 27 .mul 0 0, .bin 28 .sub 9 1,
    .bin 28 .div 28 27, .bin 28 .mul 28 27]

def selectLoad : List Prim :=
  [.bin 29 .add 23 25, .load 29 29, .bin 22 .rem 29 27]

def selectUpdate : Cmd :=
  .ifLE 28 29 .skip (.ifLE 1 2 (.bin 24 .add 22 9) .skip)

def selectBody (test : Cmd) : Cmd :=
  .seq (straight selectLoad) (.seq test selectUpdate)

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def primeSelectCmd : Cmd :=
  .seq (straight selectSetup)
    (.seq (rangeLoop 25 26 1 (selectBody primeCmd)) (.bin 2 .add 24 9))

end XYSort.RAM.WT
end

-- Solutions.PrimeProduct
section
namespace XYSort.RAM.WT
open PrefixHash Finset MS
variable {n : ℕ}
def productSetup : List Prim :=
  [.const 38 0,.const 39 39,.const 46 1]

def groupAddress : List Prim :=
  [.bin 23 .mul 38 0,.bin 23 .add 50 23]

def productBody : Cmd :=
  .seq (straight groupAddress) (.seq primeSelectCmd (.bin 46 .mul 2 46))

def primeProductCmd : Cmd :=
  .seq (straight productSetup) (rangeLoop 38 39 1 productBody)

end XYSort.RAM.WT
end

-- Solutions.RandomModulus
section
namespace XYSort.RAM.WT
open Finset Filter MS
variable {n B : ℕ}
def randomCmd : Cmd := .seq primeFill primeProductCmd

end XYSort.RAM.WT
end

-- Solutions.QueryIndex
section
namespace XYSort.RAM.WT
open MS
def querySetup (src : ℕ) : List Prim :=
  [.bin 22 .add src 9, .const 24 3, .bin 24 .mul 24 0, .bin 25 .add 45 9,
   .bin 26 .add 46 9, .bin 27 .add 51 9, .bin 28 .sub 47 53, .bin 29 .add 0 52,
   .bin 2 .mul 44 24, .bin 23 .add 22 2, .bin 2 .add 44 1,
   .bin 2 .mul 2 24, .bin 30 .add 23 2]

def queryCmd (src : ℕ) : Cmd := .seq (straight (querySetup src)) sumCmd

end XYSort.RAM.WT
end

-- Solutions.PrefixIndex
section
namespace XYSort.RAM.WT
open MS Filter PrefixHash
variable {n : ℕ}
def sums (A B : Fin n → ℕ) (p : Cell n) := A p.1 + B p.2

def build : Cmd := .seq randomCmd modelCmd

def readAt (b : Bool) : Cmd := queryCmd (if b then 49 else 43)

def allowance (n : ℕ) := 2000000011000*n^2

/-- All information used by a query. Registers 51,52,53 carry i,j,k.
No contents of the temporary register bank are required. -/
structure Ready (s : Data) (a q : ℕ) (A B : Fin n → ℕ) : Prop where
  base : Base n s
  r43 : s.reg 43=a
  r44 : s.reg 44=blocks n
  r45 : s.reg 45=ell n
  r46 : s.reg 46=q
  r47 : s.reg 47=modelBits n+3
  r49 : s.reg 49=second n a
  pos : 0<q
  small : q≤n^60
  first : Built s n a (ell n) (blocks n) q (rows A B)
  shifted : Built s n (second n a) (ell n) (blocks n) q
    (shiftRows n (modelBits n+3) (rows A B))
  exactKeys : ExactPrefixes (sums A B) (modelBits n+3) q

end XYSort.RAM.WT
end

-- Solutions.IndexLCP
section
namespace XYSort.RAM.WT
namespace PairQuery
variable {n : ℕ}
def save : List Prim :=
  [.bin 3 .mul 0 0, .bin 3 .mul 3 0, .bin 4 .mul 2 0,
    .bin 4 .add 4 52, .bin 4 .mul 4 0, .bin 4 .add 4 51, .bin 4 .mul 4 3,
    .bin 38 .add 4 38, .bin 51 .add 61 9, .bin 52 .add 62 9]

def restore : List Prim :=
  [.bin 3 .mul 0 0, .bin 3 .mul 3 0, .bin 4 .div 38 3, .bin 38 .rem 38 3,
    .bin 51 .rem 4 0, .bin 4 .div 4 0, .bin 52 .rem 4 0, .bin 3 .div 4 0]

def compareAt (b : Bool) : Cmd :=
  .seq (readAt b) (.seq (straight save) (.seq (readAt b) (straight restore)))

def yes : Cmd := .bin 38 .add 53 1

def no : Cmd := .bin 39 .sub 53 1

def adjust : Cmd := .ifLE 3 2 (.ifLE 2 3 yes no) no

def midpoint : List Prim := [.bin 53 .add 38 39,.const 2 2,.bin 53 .div 53 2]

def body (b : Bool) := Cmd.seq (straight midpoint) (.seq (compareAt b) adjust)

def loop (b : Bool) := Cmd.whileLE 38 39 (body b)

def init : List Prim := [.const 38 1,.bin 39 .add 47 9]

end PairQuery
open PairQuery
def lcpCmd (b : Bool) : Cmd := .seq (straight PairQuery.init) (.seq (loop b) (.bin 2 .add 39 9))

end XYSort.RAM.WT
end

-- Solutions.RangeCover
section
namespace XYSort.Trie
open Finset
open scoped Classical
variable {V : Type*} {S : Finset V} {f : V → ℕ} {D x s r : ℕ} {y : V}
/-- Three possible sets of answers per stored edge: either child or the
range at the endpoint itself. The padded child is used only to define
the prefix. -/
def packetDepth (D r b : ℕ) := if b = 2 then r else min D (r+1)

def packetKey (D r y b : ℕ) :=
  if b = 2 then y else (2*prefixBits D r y+b)*2^(D-(r+1))

noncomputable def packet (S : Finset V) (f : V → ℕ) (D r y b : ℕ) :=
  prefixCandidates S f D (packetDepth D r b) (packetKey D r y b)

end XYSort.Trie
end

-- Solutions.PacketIntervals
section
namespace XYSort.Trie
open Finset
open scoped Classical
structure SortedKeys {V : Type*} (S : Finset V) (f : V → ℕ) (m : ℕ) (a : ℕ → V) : Prop where
  mem : ∀ i < m, a i ∈ S
  onto : ∀ y ∈ S, ∃ i < m, a i = y
  strict : ∀ i j, i < j → j < m → f (a i) < f (a j)

end XYSort.Trie
end

-- Solutions.DepthCode
section
namespace XYSort.RAM.WT
/-- Reserve zero for a failed lookup and store each depth offset by one. -/
def encode : Option ℕ → ℕ
  | none => 0
  | some r => r+1

end XYSort.RAM.WT
end

-- Solutions.IndexAsk
section
namespace XYSort.RAM.WT
open Finset MS PrefixHash
variable {n a q D : ℕ} {s : Data} {A B : Fin n → ℕ}
def Dict (s : Data) (q D : ℕ) (S : Finset ℕ) :=
  ∀ k ≤ D, ∀ c < q, s.mem (s.reg 54+k*q+c) =
    encode (Trie.read ((Trie.dictionary S D).image (Trie.reduceRecord q)) (k,c))

end XYSort.RAM.WT
end

-- Solutions.PlanSize
section
namespace XYSort.RAM.WT
open Filter Finset
def treeRounds (Q : Finset ℕ) := 2*Nat.clog 2 Q.card+1

end XYSort.RAM.WT
end

-- Solutions.SearchPlan
section
namespace XYSort.RAM.WT
open Finset Trie
def left (D : ℕ) (Q : Finset ℕ) : ℕ :=
  if hq : 1 < Q.card then splitIndex Q hq * 2^(splitLevel Q hq)
  else if hn : Q.Nonempty then Q.min' hn else D+1

def stop (_D : ℕ) (Q : Finset ℕ) : ℕ :=
  if hq : 1 < Q.card then (splitIndex Q hq + 1) * 2^(splitLevel Q hq) else 0

/-- On reaching a singleton the last probe consumes it, regardless of
the answer. Once empty the tree stays empty at all subsequent levels. -/
def planChild (Q : Finset ℕ) (i : ℕ) : Finset ℕ :=
  if hq : 1 < Q.card then
    let j := splitLevel Q hq
    let k := splitIndex Q hq
    if i = 0 then Q \ dyadicI j k
    else if i = 1 then Q ∩ dyadicI j k
    else Q.filter ((k+1)*2^j ≤ ·)
  else ∅

/-- Number nodes breadth first, starting with the root at zero. -/
def Qstate (D : ℕ) (Q : Finset ℕ) : ℕ → Finset ℕ
  | 0 => Q
  | x+1 => planChild (Qstate D Q (x/3)) (x%3)
termination_by node => node
decreasing_by omega

end XYSort.RAM.WT
end

-- Solutions.PlanLoop
section
namespace XYSort.RAM.WT
open MS
def Plan (s : Data) (D : ℕ) (Q : Finset ℕ) :=
  ∀ node < 3^(treeRounds Q+1),
    s.mem (s.reg 59+2*node) = left D (Qstate D Q node) ∧
    s.mem (s.reg 59+2*node+1) = stop D (Qstate D Q node)

end XYSort.RAM.WT
end

-- Solutions.IndexSeek
section
namespace XYSort.RAM.WT
open Filter
def choiceSet (n : ℕ) (H : Finset ℕ) :=
  Trie.candidates (modelBits n+3) (depths (modelBits n+3) H)

end XYSort.RAM.WT
end

-- Solutions.PacketAddress
section
namespace XYSort.RAM.WT
open MS
def recordBase (base q k h : ℕ) := base+13*(k*q+h)

def recordSlot (base code : ℕ) := base+1+4*code

end XYSort.RAM.WT
end

-- Solutions.DecodedArrays
section
namespace XYSort.RAM
def decodedTime (n : ℕ) := arrayTime n + (scaleTime n + decodeTime n)

end XYSort.RAM
end

-- Solutions.RankData
section
namespace XYSort.RAM.Endpt
open Finset
/-- Each record contains 16 sample ranks. Repetition and zero padding
are immaterial. The exceptional cells need no nearby candidate. -/
def RankData {n : ℕ} (X Y : Fin n → ℝ) (s : Data) :=
  ∃ (d : ℕ) (_ : NeZero d) (x : Cell n → Fin d) (E : Finset (Cell n)) (g : ℕ → ℕ),
    s.reg 0 = n ∧ s.reg 32 = sampleSize x ∧
    Locate.Sample X Y x s (1+4*n^2) ∧
    (∀ i < 16*n^2, s.mem (1+37*n^2+i) = g i) ∧
    (∀ i < 16*n^2, g i < n^2) ∧ E.card ≤ 26*n^2/Lpar n ∧
    (∀ p ∉ E, ∃ j < 16,
                         let a := g (16*(indexCell n p).val+j)
                         let r := sampleRank x (trueRank X Y) p
                         a ≤ r+3*(Lpar n)^2 ∧ r ≤ a+3*(Lpar n)^2) ∧
    (∀ i, (bucket x (trueRank X Y) i).card ≤ (Lpar n)^5)

end XYSort.RAM.Endpt
end

-- Solutions.EndpointSetup
section
namespace XYSort.RAM.Endpt
def layout : List Prim :=
  [.const 1 1, .bin 6 .mul 0 0,
   .const 2 37, .bin 2 .mul 2 6, .bin 2 .add 1 2,
   .const 3 53, .bin 3 .mul 3 6,
   .const 4 5, .bin 4 .mul 4 6, .bin 4 .add 1 4,
   .bin 5 .mul 5 5, .bin 5 .mul 5 5, .const 6 3, .bin 5 .mul 6 5]

def setup : Cmd := .seq (straight scaleInit) (.seq logSetup (straight layout))

end XYSort.RAM.Endpt
end

-- Solutions.EndpointStep
section
namespace XYSort.RAM.Endpt
def readGuess : List Prim :=
  [.load 6 2, .bin 7 .add 6 5, .bin 8 .add 5 1]

def lowerEndpoint : Cmd :=
  .ifLE 8 6 (.bin 8 .sub 6 8) (.const 8 0)

def storePair : List Prim :=
  [.store 4 8, .bin 4 .add 4 1, .store 4 7, .bin 4 .add 4 1]

def stepCmd : Cmd :=
  .seq (straight readGuess) (.seq lowerEndpoint (straight storePair))

end XYSort.RAM.Endpt
end

-- Solutions.EndpointLoop
section
namespace XYSort.RAM.Endpt
def expand : Cmd := rangeLoop 2 3 1 stepCmd

end XYSort.RAM.Endpt
end

-- Solutions.RankExpand
section
namespace XYSort.RAM.Endpt
open Locate Finset
variable {n : ℕ}
def generate := Cmd.seq Endpt.setup expand

end XYSort.RAM.Endpt
end

-- Solutions.IndexedTarget
section
namespace XYSort.RAM.Endpt
open Finset Filter
variable {n d : ℕ} [NeZero d]
structure Model (X Y : Fin n → ℝ) (x : Cell n → Fin d) (A B : Fin n → ℤ) : Prop where
  small : ∀ i, (bucket x (trueRank X Y) i).card ≤ (Lpar n)^5
  size : sampleSize x = sampleLength n
  pos : ∀ i, 0 ≤ A i ∧ 0 ≤ B i
  inj : Function.Injective (val A B)
  length : ∀ p, intVals A B p < 2^modelBits n
  guess : GuessGuarantee x (trueRank X Y) A B (Lpar n) (modelBits n)

def Loaded (X Y : Fin n → ℝ) (x : Cell n → Fin d) (A B : Fin n → ℤ)
    (c : ℕ) (P : Program) (s : Data) :=
  ∃ l a : ℕ, Locate.Sample X Y x s (1+4*n^2) ∧
    1+53*n^2 ≤ l ∧ l+40*n ≤ a ∧ a ≤ n^5 ∧
    MS.Base n s ∧ s.reg 50=l ∧ s.reg 43=a ∧
    WT.inputArray s a (toListNat A) (toListNat B) ∧
    s.reg 42=1 ∧ WT.allowance n+(c+111600)*budget n ≤ s.reg 41 ∧
    s.reg 41+1 < radix P n ∧ Blank n s

/-- Search may supply any bounded ranks satisfying the near-rank guarantee.
The order within a record is free. The input includes the two physical indices. -/
def RanksFromIndex (cmd : Cmd) (c : ℕ) :=
  ClockSafe cmd ∧ ClockDeterministic cmd ∧
  ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70 ≤ P.factor →
    ∀ (X Y : Fin n → ℝ) {d : ℕ} [NeZero d] (x : Cell n → Fin d) (A B : Fin n → ℤ),
    Model X Y x A B → Trie.ValueCosts x (trueRank X Y) A B →
    ∀ (tape : ℕ → Fin (radix P n)) (s : Data) (a q : ℕ), a ≤ n^5 →
      1+53*n^2 ≤ a → Blank n s → Locate.Sample X Y x s (1+4*n^2) → WT.Ready s a q (toListNat A) (toListNat B) →
      ∃ t ≤ c*budget n, ∃ z, Exec P X Y tape cmd s t z ∧ RankData X Y z

def indexed (solver seek : Cmd) := Cmd.seq solver (.seq WT.build seek)

def StartModel (P : Program) (s a : Data) (n C : ℕ) :=
  a.mem = s.mem ∧ a.reg 0=n ∧ a.reg 32=sampleLength n ∧ a.reg 33=scales n ∧
  a.reg 40=n ∧ a.reg 41=C*budget n ∧ a.reg 42=1 ∧ a.reg 41+1 < radix P n

/-- Words read by the solver come from a fixed prefix of its tape. The
runtime after that prefix, the lists, and the index addresses can depend
on the prefix. Scratch registers need not be initialized by the caller. -/
def WritesModel (solver seek : Cmd) (C f e k c : ℕ) :=
  ClockSafe solver ∧ 0<C ∧ 70≤f ∧ Even (f+1) ∧ 100*C < 2^(f-5) ∧
  let P := completeProgram f C (.seq (indexed solver seek) generate)
  ∀ᶠ n : ℕ in atTop, ∃ L : ℕ, ∀ X Y : Fin n → ℝ, ∀ s : Data,
    Analyzed X Y k s → (∀ i, s.mem i < radix P n) →
    ∃ v ≤ L, ∃ bad : Finset (Words P n v),
      (bad.card:ℝ) / Fintype.card (Words P n v) ≤ (e:ℝ)/(n:ℝ)^5 ∧
      ∀ w ∉ bad, ∃ t ≤ L, v ≤ t ∧
        ∃ d : ℕ, ∃ _inst : NeZero d, ∃ (x : Cell n → Fin d) (A B : Fin n → ℤ), Model X Y x A B ∧
        ∀ tape, tapeSlice P n 0 v tape = w → ∀ a, StartModel P s a n C → Launched P X Y s a C →
          ∃ z, Exec P X Y tape (clockCore solver) a t z ∧ Loaded X Y x A B c P z

end XYSort.RAM.Endpt
end

-- Solutions.BlockIndex
section
namespace XYSort.RAM.Endpt
open Finset Filter Signed Cross
variable {n d M : ℕ} [NeZero d]
noncomputable def selectedScales (x : Cell n → Fin d) (X Y : Fin n → ℝ)
    (A B : Fin n → ℤ) (col : Bool) (p : Cell n) :=
  let R := scaleRecords x (trueRank X Y) A B (Lpar n) (modelBits n)
  if col then columnScales R ((Lpar n)^10) p.2 else rowScales R ((Lpar n)^10) p.1

end XYSort.RAM.Endpt
end

-- Solutions.RankCover
section
namespace XYSort.RAM.Endpt
open Finset
variable {n d : ℕ} [NeZero d]
def Cover4 (s : Data) (dst n : ℕ) (G : Finset (Cell n)) (rank : Cell n → ℕ) :=
  (∀ j < 4, s.mem (dst+j)<n^2) ∧ ∀ i ∈ G, ∃ j < 4, s.mem (dst+j)=rank i

end XYSort.RAM.Endpt
end

-- Solutions.PacketPass
section
namespace XYSort.RAM.Endpt
open MS WT Filter
variable {n : ℕ}
def Payload (s : Data) (base q D : ℕ) (S : Finset (Cell n)) (f rank : Cell n → ℕ) :=
  ∀ k ≤ D, ∀ v r, ((k,v),r) ∈ Trie.dictionary (S.image f) D →
    let ptr := recordBase base q k (v%q)
    ∃ y ∈ S, r ∈ Trie.nodes (S.image f) D (f y) ∧
      ((k,v),r) ∈ Trie.edgeRecords (S.image f) D (f y) r ∧
      s.mem ptr=prefixBits D r (f y)%q ∧
      ∀ j<3, (r<D ∨ j=2) → Cover4 s (recordSlot ptr j) n (Trie.packet S f D r (f y) j) rank

end XYSort.RAM.Endpt
end

-- Solutions.PayloadWords
section
namespace XYSort
namespace Trie
variable {V : Type*} {S : Finset V} {f : V → ℕ} {a : ℕ → V}
    {m D r l h i n : ℕ}
end Trie
namespace RAM.Endpt
open WT Trie
variable {n D m i l mid h r ptr q base : ℕ} {s : Data} {a : ℕ → Cell n}
    {f rank : Cell n → ℕ} {S : Finset (Cell n)} {R : ℕ → ℕ}
def PaddedRanks (m : ℕ) (a : ℕ → Cell n) (rank : Cell n → ℕ) (R : ℕ → ℕ) :=
  (∀ j ≤ m+1, R j < n^2) ∧ ∀ j < m, R (j+1) = rank (a j)

end RAM.Endpt
end XYSort
end

-- Solutions.LightLaw
section
namespace XYSort.RAM.Request
open Finset
open scoped Classical
variable {n M : ℕ} {U : Program}
def den (n : ℕ) := lightDen n (Hpar n)

theorem den_pos (n : ℕ) : 0 < den n := NeZero.pos (lightDen n (Hpar n))

def offset (n k : ℕ) (b : Bool) (i : Fin n) :=
  k*(2*n) + ((if b then n else 0)+i.val)

theorem offset_lt (k : Fin (count n)) (b : Bool) (i : Fin n) :
    offset n k.val b i < count n * (2*n) := by
  have h := Nat.mul_le_mul_right (2*n) (show k.val+1 ≤ count n from k.isLt)
  rw [Nat.succ_mul] at h
  unfold offset
  split <;> omega

def stage (t : Fin (roundCount n)) (j : Fin (ell n)) : Fin (count n) := finProdFinEquiv (t,j)

abbrev Slot (n : ℕ) := Fin (roundCount n) × Fin (ell n) × Bool × Fin n

def slot (hs : count n * (2*n) ≤ n^2) (a : Slot n) : Fin (n^2) :=
  ⟨_,(offset_lt (stage a.1 a.2.1) a.2.2.1 a.2.2.2).trans_le hs⟩

def view (w : Slot n → Fin (den n)) : RoundTape n :=
  fun t j => (fun i => w (t,j,false,i),fun i => w (t,j,true,i))

def drawn (hs : count n * (2*n) ≤ n^2) (w : Fin (n^2) → Fin (radix U n)) : RoundTape n :=
  view fun i => ⟨(w (slot hs i)).val % den n,Nat.mod_lt _ (den_pos _)⟩

end XYSort.RAM.Request
end

-- Solutions.LightRead
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data}
def Loaded (s : Data) (w : Fin (n^2) → Fin (radix U n)) :=
  ∀ i : Fin (n^2), s.mem (n^4+i.val) = (w i).val

def mark : Cmd := .ifLE 13 9 (.const 8 1) .skip

end XYSort.RAM.Request
end

-- Solutions.UnionFind
section
namespace XYSort.RAM.UF
open MS
variable {N a x y r h n : ℕ} {s z : Data}
def loadParent : List Prim :=
  [.const 5 4,.bin 5 .mul 5 3,.bin 5 .add 20 5,.load 4 5]

def follow : Cmd := .bin 3 .add 4 9

def progress : Cmd := .ifLE 3 4 (.ifLE 4 3 (.const 6 0) follow) follow

def up : Cmd := .seq (straight loadParent) progress

def ascend : Cmd := .whileLE 1 6 up

def beginAt (j : ℕ) : List Prim := [.bin 3 .add j 9,.const 6 1]

def findRoot (j : ℕ) := Cmd.seq (straight (beginAt j)) ascend

end XYSort.RAM.UF
end

-- Solutions.UnionStart
section
namespace XYSort.RAM.UF
open MS
variable {N a x n : ℕ} {s z : Data}
def singleton : List Prim :=
  [.bin 3 .sub 2 1,.const 4 4,.bin 4 .mul 4 3,.bin 4 .add 20 4,.store 4 3,
   .bin 4 .add 4 1,.store 4 1,.bin 4 .add 4 1,.store 4 9,.bin 4 .add 4 1,.store 4 9]

def init : Cmd := .seq (.const 2 1) (rangeLoop 2 21 1 (straight singleton))

end XYSort.RAM.UF
end

-- Solutions.UnionTest
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a x y n : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {f : V → ℕ}
def mark : Cmd := .ifLE 7 3 (.ifLE 3 7 (.const 2 0) (.const 2 1)) (.const 2 1)

def test : Cmd := .seq (findRoot 21)
  (.seq (.bin 7 .add 3 9) (.seq (findRoot 22) mark))

end XYSort.RAM.UF
end

-- Solutions.UnionLink
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a x y n t b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {f : V → ℕ}
def fetch : List Prim :=
  [.const 5 4,.bin 10 .mul 5 7,.bin 10 .add 20 10,.bin 11 .mul 5 3,.bin 11 .add 20 11,
   .bin 12 .add 10 1,.load 12 12,.bin 13 .add 11 1,.load 13 13]

def push (c p j dir : ℕ) : List Prim :=
  [.store c j,.bin 14 .add c 1,.bin 14 .add 14 1,.store 14 23,.bin 14 .add 14 1,
   .store 14 dir,.bin 14 .add p 1,.bin 15 .add 12 13,.store 14 15]

def attach : Cmd :=
  .seq (straight fetch) (.ifLE 12 13 (straight (push 10 11 3 1)) (straight (push 11 10 7 9)))

def insertEdge := Cmd.seq test (.ifLE 1 2 attach .skip)

end XYSort.RAM.UF
end

-- Solutions.SignedBits
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {p t a c : ℕ} {s z : Data} {x y : ℤ}
def roundShift (k : ℕ) (x : ℤ) := (x / 2^k + 1) / 2

end XYSort.RAM.FP
end

-- Solutions.ChosenBatch
section
namespace XYSort.RAM.Gap.Propose
open Cross Signed MS
variable {M n K : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} [NeZero (lightR n)]
  {B : Batches tag P Q (lightR n) K}
/-- A single choice of witnesses depends on the mathematical batches.
All successful executions, including those with different seed words,
must use that very choice. -/
def Shared (B : Batches tag P Q (lightR n) K) (D : HeavyData n M K) : Prop :=
  HeavyOK tag P Q (lightR n) D ∧ Chosen B D ∧ ∀ y, Batch.Out y B → Hints y tag P Q D

def Locked (B : Batches tag P Q (lightR n) K) (D : HeavyData n M K) :=
  ∃ h : ∃ E, Shared B E, D=Classical.choose h

end XYSort.RAM.Gap.Propose
end

-- Solutions.UnionProduce
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
/-- Auxiliary labels consist of the gap of the selected occurrence less
the single fresh variable. Only the second term survives projection. -/
def produceAux : List Prim :=
  [.bin 2 .div 47 36,.bin 2 .add 38 2,.bin 2 .add 32 2,.load 11 2,
   .const 12 0,.const 13 0,.const 14 0]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.PivotProject
section
namespace XYSort.Pivot.Project
open Matrix Finset
open scoped Classical
noncomputable section
variable {q M : ℕ} {K : Type} [Field K]
abbrev Vec (q : ℕ) (K : Type) := Fin q → K

abbrev Mat (q : ℕ) (K : Type) := Matrix (Fin q) (Fin q) K

def cut (Q : Mat q K) (a : Vec q K) (k : Fin q) : Mat q K :=
  Matrix.of fun i j => (a ᵥ* Q) k * Q i j - Q i k * (a ᵥ* Q) j

variable {g : Fin M → Vec q K} {P : Finset (Fin M)} {Q : Mat q K} {t : Fin M}
def choices (a : Vec q K) := univ.filter (fun i => a i≠0)

def next (Q : Mat q K) (a : Vec q K) :=
  if h : (choices (a ᵥ* Q)).Nonempty then cut Q a ((choices (a ᵥ* Q)).max' h) else Q

def before (P : Finset (Fin M)) (l : ℕ) := P.filter (fun i => i.val < l)

def projector (g : Fin M → Vec q K) (P : Finset (Fin M)) : ℕ → Mat q K
  | 0 => 1
  | l+1 => if h : l<M then
      if (⟨l,h⟩ : Fin M)∈P then next (projector g P l) (g ⟨l,h⟩) else projector g P l
    else projector g P l

def Hits (g : Fin M → Vec q K) (P : Finset (Fin M)) (w : Fin 20 → Vec q K) :=
  ∀ t ∈ P, ∃ i, g t ⬝ᵥ projector g P t.val *ᵥ w i ≠ 0

end
end XYSort.Pivot.Project
end

-- Solutions.PivotVectorRisk
section
namespace XYSort.Pivot.Project
open Matrix Finset
open scoped Classical
noncomputable section
variable {q M p B : ℕ} {K : Type} [Field K] [Fintype K]
abbrev Probe (q : ℕ) (K : Type) := Fin 20 → Vec q K

def vecEquiv (q p : ℕ) [NeZero p] : (Fin (20*q) → Fin p) ≃ Probe q (ZMod p) :=
  (finProdFinEquiv.symm.arrowCongr (ZMod.finEquiv p).toEquiv).trans (Equiv.curry _ _ _)

def probes (q p : ℕ) [NeZero p] (w : Fin (20*q) → Fin B) : Probe q (ZMod p) :=
  vecEquiv q p (wordSample p w)

end
end XYSort.Pivot.Project
end

-- Solutions.PivotSeed
section
namespace XYSort.Pivot.Project
open Finset Filter PrefixHash RAM.WT Blocks
open scoped Classical
noncomputable section
variable {q M n B : ℕ} {g : Fin M → Fin q → ℤ} {P good : Finset (Fin M)}
abbrev Seed (n B : ℕ) := Fin (40*n) → Fin B

def chunks (n B : ℕ) : Seed n B ≃ (Fin 40 → Fin n → Fin B) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)

def valid (g : Fin M → Fin q → ℤ) (P good : Finset (Fin M)) (p : Prime n) :=
  ∀ t∈good, t∈P ↔ reduced g p t ∉ Submodule.span (ZMod p.val)
    (reduced g p '' ↑(before P t.val))

end
end XYSort.Pivot.Project
end

-- Solutions.PivotSeedLaw
section
namespace XYSort.Pivot.Project
open Finset Filter PrefixHash RAM.WT Blocks
open scoped Classical
noncomputable section
variable {q M n B : ℕ} {g : Fin M → Fin q → ℤ} {P good : Finset (Fin M)}
    {α : Fin M → Fin M → ℚ}
def Eligible (g : Fin M → Fin q → ℤ) (P good : Finset (Fin M))
    (len : 20*q≤40*n) (w : Seed n B) (p : Prime n) :=
  valid g P good p ∧ Hits (reduced g p) P (probes q p.val (tapePrefix len w))

def Reliable (g : Fin M → Fin q → ℤ) (P good : Finset (Fin M))
    (len : 20*q≤40*n) (w : Seed n B) :=
  ∃ x : Tape (primes n),
    (∀ i, primeChoice (chunks n B w i)=(x i).val) ∧
    (univ.filter fun i => ¬Eligible g P good len w (x i)).card < 20

end
end XYSort.Pivot.Project
end

-- Solutions.UnionTwoLayers
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {G B : Vertex n → Fin q → ℤ}
  {v : Fin q → ZMod p}
def both := Cmd.seq (evaluate true) (evaluate false)

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionOracle
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M K q h m k b : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G : Vertex n → Fin q → ℤ}
def forward : Cmd := .seq (straight regsOps) (.seq clean (.seq (transfer false) (.seq both finish)))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.PivotDot
section
namespace XYSort.RAM.PJ
open Matrix Finset MS Pivot.Project
variable {n q p m a b : ℕ} [NeZero p]
def dotOps (rev : Bool) : List Prim :=
  [.bin 8 .mul (if rev then 6 else 2) 22,.bin 8 .add 8 (if rev then 2 else 6),
   .bin 8 .add 24 8,.load 8 8,.bin 10 .add 25 6,.load 10 10,.bin 10 .rem 10 23,
   .bin 8 .mul 8 10,.bin 4 .add 4 8,.bin 4 .rem 4 23]

def dot (rev : Bool) := Cmd.seq (straight dotInit) (rangeLoop 6 7 1 (straight (dotOps rev)))

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
def mvCmd (rev : Bool) := tabulate 22 26 (dot rev)

end XYSort.RAM.PJ
end

-- Solutions.PivotColumn
section
namespace XYSort.RAM.PJ
open Matrix Finset MS Pivot.Project
open scoped Classical
variable {n q p a b c : ℕ} {s : Data}
  (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
def eyeOps : List Prim :=
  [.const 4 1,.bin 5 .div 2 22,.bin 6 .rem 2 22,.bin 5 .sub 5 6]

def eye := tabulate 27 24 (.seq (straight eyeOps) (.ifLE 1 5 (.const 4 0) .skip))

def pickOps : List Prim := [.bin 8 .add 26 2,.load 8 8]

def pickBody := Cmd.seq (straight pickOps) (.ifLE 1 8 (.bin 28 .add 2 9) .skip)

def pick := Cmd.seq (straight (tabInit 22)) (rangeLoop 2 3 1 pickBody)

end XYSort.RAM.PJ
end

-- Solutions.PivotCut
section
namespace XYSort.RAM.PJ
open Matrix Finset MS Pivot.Project
def columnOps : List Prim :=
  [.bin 4 .mul 2 22,.bin 4 .add 4 28,.bin 4 .add 24 4,.load 4 4]

def column := tabulate 22 29 (straight columnOps)

def cutOps : List Prim :=
  [.bin 6 .add 26 28,.load 6 6,.bin 7 .add 24 2,.load 7 7,.bin 6 .mul 6 7,
   .bin 6 .rem 6 23,.bin 6 .add 6 23,.bin 7 .div 2 22,.bin 7 .add 29 7,.load 7 7,
   .bin 8 .rem 2 22,.bin 8 .add 26 8,.load 8 8,.bin 7 .mul 7 8,.bin 7 .rem 7 23,
   .bin 4 .sub 6 7,.bin 4 .rem 4 23]

def cutCmd := tabulate 27 24 (straight cutOps)

end XYSort.RAM.PJ
end

-- Solutions.PivotPair
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
variable {n M q p a : ℕ} [Fact p.Prime] {Φ : Input n → Fin q → ℤ}
  {P Q : Fin M → IndexPair n}
def pairOps (src : ℕ) : List Prim :=
  [.bin 4 .div src 0,.bin 5 .rem src 0,.bin 4 .add 23 4,.load 4 4,.bin 5 .add 0 5,
   .bin 5 .add 23 5,.load 5 5,.bin 4 .add 4 5,.bin 4 .rem 4 80]

def testStart : List Prim := [.bin 23 .mul 26 97,.bin 23 .add 88 23]

def testOne := Cmd.seq (straight testStart) (.seq (straight (pairOps 28))
  (.seq (.bin 6 .add 4 9) (.seq (straight (pairOps 29))
    (.seq (.bin 4 .sub 4 6) (.ifLE 1 4 (.const 25 1) .skip)))))

end XYSort.RAM.PJ
end

-- Solutions.PivotUpdate
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix
def armOps : List Prim :=
  [.bin 22 .add 81 9,.bin 23 .add 80 9,.bin 24 .add 83 9,.bin 25 .add 85 9,
   .bin 26 .add 86 9,.bin 27 .mul 81 81,.bin 29 .add 87 9]

def update := Cmd.seq (straight armOps) (.seq (mvCmd true) (.seq pick (.seq column cutCmd)))

def reset := Cmd.seq (straight armOps) eye

end XYSort.RAM.PJ
end

-- Solutions.PivotProbe
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix
variable {n M q p : ℕ} [Fact p.Prime] {Φ : Input n → Fin q → ℤ}
  {P Q : Fin M → IndexPair n} {tag : Fin M → Fin (matchingCount n)}
  {good : Finset (Fin M)} {D : Data → Prop}
def probeOps : List Prim :=
  [.bin 22 .add 81 9,.bin 23 .add 80 9,.bin 24 .add 83 9,.bin 25 .mul 81 98,
   .bin 25 .add 92 25,.bin 26 .add 84 9,.bin 60 .add 80 9,.bin 61 .add 81 9,
   .bin 62 .add 84 9,.bin 63 .mul 98 97,.bin 63 .add 88 63]

def generate := Cmd.seq (straight probeOps) (mvCmd false)

def evalOne (eval : Cmd) := Cmd.seq generate eval

end XYSort.RAM.PJ
end

-- Solutions.PivotCheck
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix
variable {n M q p : ℕ} [Fact p.Prime] {Φ : Input n → Fin q → ℤ}
  {P Q : Fin M → IndexPair n} {tag : Fin M → Fin (matchingCount n)}
  {A : Mat q (ZMod p)} {w : Probe q (ZMod p)}
def fetchOps : List Prim :=
  [.bin 28 .add 93 100,.load 28 28,.bin 29 .add 95 28,.load 29 29,
   .bin 28 .add 94 28,.load 28 28,.bin 28 .add 95 28,.load 28 28,
   .const 25 0,.const 26 0,.const 27 19]

def testAll := Cmd.seq (straight fetchOps) (rangeLoop 26 27 1 testOne)

end XYSort.RAM.PJ
end

-- Solutions.PivotCache
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix
variable {n M q p a b : ℕ} {D : Data → Prop} {s v z : Data}
    {Φ : Input n → Fin q → ℤ} {eval : Cmd} {cost : ℕ}
    {P Q : Fin M → IndexPair n} {tag : Fin M → Fin (matchingCount n)} {good : Finset (Fin M)}
def cacheInit : List Prim := [.const 98 0,.const 99 19]

def cache (eval : Cmd) := Cmd.seq (straight cacheInit) (rangeLoop 98 99 1 (evalOne eval))

end XYSort.RAM.PJ
end

-- Solutions.PivotRefresh
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix
variable {n M q p B : ℕ} {D : Data → Prop} {s v z : Data}
    {Φ : Input n → Fin q → ℤ} {eval back : Cmd} {cost : ℕ}
    {P Q : Fin M → IndexPair n} {tag : Fin M → Fin (matchingCount n)} {good : Finset (Fin M)}
def reverseOps : List Prim :=
  [.bin 60 .add 80 9,.bin 61 .add 81 9,.bin 62 .add 85 9,.bin 63 .add 100 9]

def refresh (eval back : Cmd) :=
  Cmd.seq (straight reverseOps) (.seq back (.seq update (cache eval)))

end XYSort.RAM.PJ
end

-- Solutions.PivotFire
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
open scoped Classical
variable {n M q p B : ℕ} {D : Data → Prop} {s v z : Data}
    {Φ : Input n → Fin q → ℤ} {eval back : Cmd} {cost : ℕ}
    {P Q : Fin M → IndexPair n} {tag : Fin M → Fin (matchingCount n)} {good : Finset (Fin M)}
def permitOps : List Prim := [.bin 30 .add 96 100,.load 30 30]

def permit := Cmd.seq (straight permitOps)
  (.ifLE 81 102 (.const 25 0) (.ifLE 1 30 (.const 25 0) .skip))

def checkRow := Cmd.seq testAll permit

def incrementOps : List Prim :=
  [.bin 31 .add 89 100,.load 32 31,.bin 32 .add 32 1,.store 31 32,.bin 102 .add 102 1]

def process (eval back : Cmd) :=
  Cmd.seq checkRow (.ifLE 25 9 .skip (.seq (refresh eval back) (straight incrementOps)))

end XYSort.RAM.PJ
end

-- Solutions.PivotRows
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
open scoped Classical
def scanInit : List Prim := [.const 100 0,.bin 101 .sub 82 1,.const 102 0]

def scan (eval back : Cmd) := Cmd.seq (straight scanInit) (rangeLoop 100 101 1 (process eval back))

end XYSort.RAM.PJ
end

-- Solutions.PivotTrial
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
open scoped Classical
def trial (eval back : Cmd) := Cmd.seq reset (.seq (cache eval) (scan eval back))

end XYSort.RAM.PJ
end

-- Solutions.PivotChoose
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot Pivot.Project Matrix Finset
open scoped Classical
def pickPrimeOps : List Prim := [.bin 23 .mul 103 0,.bin 23 .add 92 23]

def chooseTrial (eval back : Cmd) :=
  Cmd.seq (straight pickPrimeOps) (.seq WT.primeSelectCmd (.seq (.bin 80 .add 2 9) (trial eval back)))

end XYSort.RAM.PJ
end

-- Solutions.CutCount
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N b k H : ℕ} {s : Data} {C : Finset ℕ}
open scoped Classical
def hist (n r : ℕ) := 233*n^5+r

def flag (n r i : ℕ) := 235*n^5+(r*n^2+i)

end XYSort.RAM.Cut
end

-- Solutions.CutFire
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N i k b : ℕ} {s a z : Data} {W : ℕ → ℕ}
structure Tables (s : Data) (n N : ℕ) (W : ℕ → ℕ) : Prop where
  forward : ∀ j≤N, s.mem (231*n^5+j)=binScan W j
  backward : ∀ j≤N, s.mem (232*n^5+j)=binReverse N W j
  fits : ∀ j≤N, binScan W j ≤ 4*n^60 ∧ binReverse N W j ≤ 4*n^60

end XYSort.RAM.Cut
end

-- Solutions.PivotVotes
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot Pivot.Project Matrix Finset PrefixHash
open scoped Classical
variable {n M q p N : ℕ} {D : Data → Prop} {s v z : Data}
    {eval back : Cmd} {cost : ℕ}
def votingInit : List Prim := [.const 103 0,.const 104 39]

def voting (eval back : Cmd) :=
  Cmd.seq (straight votingInit) (rangeLoop 103 104 1 (chooseTrial eval back))

end XYSort.RAM.PJ
end

-- Solutions.LiveIndex
section
namespace XYSort.RAM.Endpt
open MS WT
variable {n d a q : ℕ} [NeZero d] {s z : Data}
def AtDict (s : Data) (base q D : ℕ) (S : Finset ℕ) :=
  Dict ⟨fun _ => base,s.mem⟩ q D S

def AtPlan (s : Data) (base D : ℕ) (Q : Finset ℕ) :=
  Plan ⟨fun _ => base,s.mem⟩ D Q

end XYSort.RAM.Endpt
end

-- Solutions.RecordSetup
section
namespace XYSort.RAM.Endpt
variable {n : ℕ}
def dir (col : Bool) : ℕ := if col then 82 else 81

def di (b : Bool) : ℕ := if b then 84 else 83

def pay (b : Bool) : ℕ := if b then 86 else 85

def coord (p : Cell n) (col : Bool) : ℕ := if col then p.2.val else p.1.val

end XYSort.RAM.Endpt
end

-- Solutions.RankCatalog
section
namespace XYSort.RAM.Endpt
open MS WT Filter
variable {n d a q : ℕ} [NeZero d] {X Y : Fin n → ℝ} {x : Cell n → Fin d}
  {A B : Fin n → ℤ} {s : Data}
def directory (s : Data) (p : Cell n) (col : Bool) :=
  s.reg (dir col)+2*coord p col

structure Guide (n : ℕ) (s : Data) (u : ℕ) (Q : Finset ℕ) : Prop where
  start : 1+53*n^2 ≤ u
  bound : u+1 < n^70
  rounds : s.mem u = treeRounds Q
  small : s.mem u < n^70
  lo : 1+53*n^2 ≤ s.mem (u+1)
  hi : s.mem (u+1)+2*n+3 < n^70
  plan : AtPlan s (s.mem (u+1)) (modelBits n+3) Q

structure Grid (s : Data) (b : Bool) (q : ℕ) (S : Finset (Cell n))
    (f rank : Cell n → ℕ) : Prop where
  loD : 1+53*n^2 ≤ s.reg (di b)
  hiD : s.reg (di b)+(modelBits n+3+1)*q < n^70
  loP : 1+53*n^2 ≤ s.reg (pay b)
  hiP : s.reg (pay b)+13*((modelBits n+3+1)*q) < n^70
  dict : AtDict s (s.reg (di b)) q (modelBits n+3) (S.image f)
  payload : Payload s (s.reg (pay b)) q (modelBits n+3) S f rank

structure Catalog (X Y : Fin n → ℝ) (x : Cell n → Fin d) (A B : Fin n → ℤ)
    (a q : ℕ) (s : Data) : Prop where
  space : 1+53*n^2 ≤ a
  limit : a ≤ n^5
  ready : WT.Ready s a q (toListNat A) (toListNat B)
  sample : Locate.Sample X Y x s (1+4*n^2)
  size : s.reg 80=sampleSize x
  nonempty : (chosenCells x).Nonempty
  guides : ∀ p col, Guide n s (directory s p col) (choiceSet n (selectedScales x X Y A B col p))
  grids : ∀ b, Grid s b q (chosenCells x) (Trie.reprValues (intVals A B) (modelBits n+3) b)
    (sampleRank x (trueRank X Y))

end XYSort.RAM.Endpt
end

-- Solutions.PacketStore
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie
variable {n : ℕ}
def fetch : List Prim :=
  [.bin 3 .mul 53 46,.bin 3 .add 3 2,.const 4 13,.bin 4 .mul 4 3,
    .bin 4 .add 60 4,.bin 3 .add 54 3,.bin 5 .add 55 1,
    .bin 6 .add 56 57,.load 10 6,.bin 6 .add 6 1,.load 11 6,
    .bin 6 .add 56 58,.load 12 6,.bin 6 .add 6 1,.load 13 6,
    .bin 6 .add 56 59,.load 14 6,.bin 6 .add 6 1,.load 15 6]

variable (P : Program) (X Y : Fin n → ℝ)
def storeTwo (x y : ℕ) : Cmd :=
  straight [.bin 4 .add 4 1,.store 4 x,.bin 4 .add 4 1,.store 4 y]

def stores : Cmd :=
  .seq (straight [.store 3 5,.store 4 61]) (.seq (storeTwo 10 11) (.seq (storeTwo 12 13) (.seq (storeTwo 12 13) (.seq (storeTwo 14 15) (.seq (storeTwo 10 11) ((storeTwo 14 15)))))))

def put : Cmd := .seq (straight fetch) stores

end XYSort.RAM.Endpt.Build
end

-- Solutions.EdgeWidth
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie Finset
variable {n j t lowDepth r k i : ℕ}
def widthTest : Cmd :=
  .seq (straight [.bin 4 .add 2 2, .bin 5 .add 53 4, .bin 6 .rem 53 4])
    (.ifLE 6 9 .skip (.bin 5 .add 3 1))

def grow : Cmd := .whileLE 5 3 (.seq (.bin 2 .add 2 2) widthTest)

def advance : Cmd :=
  .seq (straight [.const 2 1, .bin 3 .add 55 1]) (.seq widthTest (.seq grow (.bin 53 .add 53 2)))

end XYSort.RAM.Endpt.Build
end

-- Solutions.EdgeInterface
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie
variable {n : ℕ}
def edgeSetup (b : Bool) : Cmd :=
  .seq (straight [.bin 61 .add 53 9,.bin 53 .add 55 9])
    (.seq (readAt b) (straight [.bin 53 .add 61 9,.bin 61 .add 2 9]))

def edgeBody (b : Bool) : Cmd := .seq (readAt b) (.seq put advance)

def edgeLoop (b : Bool) : Cmd := .whileLE 53 55 (edgeBody b)

def edgeCmd (b : Bool) : Cmd := .seq (edgeSetup b) (edgeLoop b)

end XYSort.RAM.Endpt.Build
end

-- Solutions.EdgeRead
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie
namespace ProbeEdge
variable {n a q w m i j : ℕ} {A B : Fin n → ℕ} {e : ℕ → Cell n}
  {P : Program} {s z : Data}
def otherOps : List Prim :=
  [.bin 2 .add 64 68,.load 2 2,.bin 61 .div 2 0,.bin 62 .rem 2 0]

def otherLcp (b : Bool) := Cmd.seq (straight otherOps) (lcpCmd b)

end ProbeEdge
end XYSort.RAM.Endpt.Build
end

-- Solutions.EdgePrepareSpec
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie
namespace ProbeEdge
def anchorOps : List Prim :=
  [.bin 2 .add 64 63,.load 2 2,.bin 51 .div 2 0,.bin 52 .rem 2 0]

def depthCmd (b leaf : Bool) : Cmd :=
  if leaf then .bin 55 .add 47 9 else
    .ifLE 63 9 (.const 55 0)
      (.seq (.bin 68 .sub 63 1) (.seq (otherLcp b) (.bin 55 .add 2 9)))

def midpoint : List Prim :=
  [.bin 68 .sub 38 1,.bin 68 .add 68 39,.const 2 2,.bin 68 .div 68 2,.bin 53 .add 55 9]

def advanceCut : Cmd := .seq (.bin 38 .add 68 1) (.bin 38 .add 38 1)

def reduceCut : Cmd := .bin 39 .add 68 9

def choose (yes no : Cmd) : Cmd := .ifLE 3 2 (.ifLE 2 3 yes no) no

def changeCut (right : Bool) :=
  if right then choose advanceCut reduceCut else choose reduceCut advanceCut

def cutBody (b right : Bool) :=
  Cmd.seq (straight midpoint) (.seq (straight otherOps) (.seq (PairQuery.compareAt b) (changeCut right)))

def cutLoop (b right : Bool) := Cmd.whileLE 38 39 (cutBody b right)

def initCut (right : Bool) : List Prim :=
  if right then [.bin 38 .add 63 1,.bin 39 .add 65 9] else [.const 38 1,.bin 39 .add 63 9]

def cutCmd (b right : Bool) :=
  Cmd.seq (straight (initCut right))
    (.seq (cutLoop b right) (.bin (if right then 59 else 57) .add 39 9))

def leftLow (b : Bool) : Cmd :=
  .ifLE 57 9 (.const 58 0)
    (.seq (.bin 68 .sub 57 1) (.seq (otherLcp b) (.bin 58 .add 2 9)))

def rightLow (b : Bool) : Cmd :=
  .ifLE 65 59 (.const 2 0) (.seq (.bin 68 .add 59 9) (otherLcp b))

def finishLow : Cmd :=
  .seq (.ifLE 58 2 (.bin 53 .add 2 1) (.bin 53 .add 58 1)) (.bin 58 .add 63 9)

def lowCmd (b : Bool) : Cmd :=
  .ifLE 55 9 (.seq (.const 53 0) (.bin 58 .add 65 9))
    (.seq (leftLow b) (.seq (rightLow b) finishLow))

end ProbeEdge
open ProbeEdge
def prepareCmd (b leaf : Bool) :=
  Cmd.seq (straight anchorOps) (.seq (depthCmd b leaf)
    (.seq (cutCmd b false) (.seq (cutCmd b true) (lowCmd b))))

end XYSort.RAM.Endpt.Build
end

-- Solutions.GridEntry
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie Finset
variable {n a q d p w u m i : ℕ} {s z : Data} {S : Finset (Cell n)}
  {e : ℕ → Cell n} {R : ℕ → ℕ} {A B : Fin n → ℕ} {b : Bool}
  {P : Program} {rank : Cell n → ℕ}
abbrev reprF (A B : Fin n → ℕ) (b : Bool) := reprValues (sums A B) (modelBits n+3) b

def makeEdge (b leaf : Bool) := Cmd.seq (prepareCmd b leaf) (edgeCmd b)

end XYSort.RAM.Endpt.Build
end

-- Solutions.GridLoop
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie Finset
variable {n a q d p w u m i : ℕ} {s z : Data} {S : Finset (Cell n)}
  {e : ℕ → Cell n} {R : ℕ → ℕ} {A B : Fin n → ℕ} {b : Bool}
  {P : Program} {rank : Cell n → ℕ}
def twoEdges (b : Bool) := Cmd.seq (makeEdge b false) (makeEdge b true)

def gridInit : List Prim := [.const 63 0,.bin 69 .sub 65 1]

def gridLoop (b : Bool) := Cmd.seq (straight gridInit) (rangeLoop 63 69 1 (twoEdges b))

end XYSort.RAM.Endpt.Build
end

-- Solutions.ThresholdStep
section
namespace XYSort.RAM.WT.Freq
open MS
variable {n a b W T t g c : ℕ} {s z : Data}
def incOps : List Prim :=
  [.bin 5 .mul 3 24,.bin 6 .add 22 5,.bin 6 .add 6 4,.load 7 6,.bin 7 .add 7 1,.store 6 7]

def pushOps : List Prim :=
  [.bin 10 .add 23 5,.load 11 10,.bin 11 .add 11 1,.store 10 11,
   .bin 12 .add 10 11,.bin 13 .sub 4 1,.store 12 13]

def pushIf := Cmd.ifLE 1 4 (.ifLE 7 25 (.ifLE 25 7 (straight pushOps) .skip) .skip) .skip

def step := Cmd.seq (straight incOps) pushIf

end XYSort.RAM.WT.Freq
end

-- Solutions.ThresholdScan
section
namespace XYSort.RAM.WT.Freq
open MS
variable {n a b W T m i l r h : ℕ} {s z : Data}
def inputs (col : Bool) : List Prim :=
  [.bin 2 .sub 20 1,.bin 3 .div 2 28,.bin 3 .add 26 3,.load 3 3,
   .bin 3 (if col then .rem else .div) 3 0,.bin 4 .add 27 2,.load 4 4]

def scan (col : Bool) := Cmd.seq (.const 20 1)
  (rangeLoop 20 29 1 (.seq (straight (inputs col)) step))

end XYSort.RAM.WT.Freq
end

-- Solutions.IndexScale
section
namespace XYSort.RAM.WT
open Finset
namespace ScalePair
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
def maxCmd : Cmd := .ifLE 2 63 (.bin 2 .add 63 9) .skip

def differences : List Prim :=
  [.const 5 3,.bin 5 .sub 47 5,.bin 2 .sub 47 2,.bin 3 .sub 2 1,.const 4 2,.bin 4 .sub 2 4]

def cut (j : ℕ) : Cmd := .ifLE j 5 .skip (.const j 0)

def chooseCmd : Cmd :=
  .seq maxCmd (.seq (straight differences) (.seq (cut 2) (.seq (cut 3) (cut 4))))

end ScalePair
def scaleCmd : Cmd :=
  .seq (lcpCmd false) (.seq (.bin 63 .add 2 9) (.seq (lcpCmd true) ScalePair.chooseCmd))

end XYSort.RAM.WT
end

-- Solutions.IndexScaleSlot
section
namespace XYSort.RAM.WT.Record
open Bucket
variable {n d : ℕ} [NeZero d]
def address : List Prim :=
  [.bin 7 .div 64 67, .bin 8 .rem 64 67, .bin 8 .add 7 8, .bin 8 .sub 8 66]

def readPair : List Prim :=
  [.bin 7 .add 69 7, .load 7 7, .bin 51 .div 7 0, .bin 52 .rem 7 0,
   .bin 8 .add 69 8, .load 8 8, .bin 61 .div 8 0, .bin 62 .rem 8 0]

def empty : List Prim := [.const 2 0, .const 3 0, .const 4 0]

def evaluate : Cmd :=
  .seq (straight address) (.ifLE 68 8 (straight empty) (.seq (straight readPair) scaleCmd))

def emit : List Prim :=
  [.bin 5 .add 64 64, .bin 5 .add 5 64, .bin 5 .add 70 5,
   .store 5 2, .bin 5 .add 5 1, .store 5 3, .bin 5 .add 5 1, .store 5 4]

def step : Cmd := .seq evaluate (straight emit)

end XYSort.RAM.WT.Record
end

-- Solutions.IndexScaleRecord
section
namespace XYSort.RAM.WT
open Bucket
variable {n d : ℕ} [NeZero d]
namespace Record
/-- Input configuration: register 68 is the sample length, register 69
points to the sorted sample and 70 points to the output. -/
def setup : List Prim :=
  [.bin 66 .mul 45 45, .bin 66 .mul 66 66, .bin 67 .add 66 66, .bin 66 .add 67 66,
   .bin 67 .add 66 66, .bin 67 .add 67 1, .bin 65 .mul 68 67, .bin 65 .sub 65 1,
   .const 64 0]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
end Record
def recordCmd : Cmd :=
  .ifLE 68 9 .skip (.seq (straight Record.setup) (rangeLoop 64 65 1 Record.step))

end XYSort.RAM.WT
end

-- Solutions.ScaleScan
section
namespace XYSort.RAM.WT.Freq
open MS Endpt Filter
variable {n a q d : ℕ} [NeZero d] {X Y : Fin n → ℝ} {x : Cell n → Fin d}
  {A B : Fin n → ℤ} {s z : Data}
def power (j : ℕ) : ℕ → Cmd
  | 0 => .const j 1
  | k+1 => .seq (power j k) (.bin j .mul j 0)

def scanAt (k : ℕ) (col : Bool) := Cmd.seq (power 22 k) (.seq (power 23 (k+1)) (scan col))

end XYSort.RAM.WT.Freq
end

-- Solutions.GridSetup
section
namespace XYSort.RAM.Endpt.Build
open WT WT.Freq MS
variable {n a q m : ℕ} {P : Program}
def gridLinks (b : Bool) : List Prim :=
  [.bin 65 .add 80 9, .bin (di b) .add 54 9, .bin (pay b) .add 60 9]

def gridSetup (b : Bool) : Cmd :=
  .seq (power 54 (if b then 65 else 63)) (.seq (power 56 14)
    (.seq (power 60 (if b then 66 else 64)) (.seq (power 64 13) (straight (gridLinks b)))))

end XYSort.RAM.Endpt.Build
end

-- Solutions.OneGrid
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie Finset
variable {n a q m : ℕ} {s z : Data} {S : Finset (Cell n)}
  {e : ℕ → Cell n} {R : ℕ → ℕ} {A B : Fin n → ℕ} {b : Bool}
  {P : Program} {rank : Cell n → ℕ}
def putGrid (b : Bool) := Cmd.seq (gridSetup b) (gridLoop b)

structure SortedSample (s : Data) (A B : Fin n → ℕ) (S : Finset (Cell n)) (rank : Cell n → ℕ)
    (a q m : ℕ) (e : ℕ → Cell n) (R : ℕ → ℕ) : Prop where
  ok : WT.Ready s a q A B
  r80 : s.reg 80=m
  sorted : ∀ b, SortedKeys S (reprF A B b) m e
  pad : PaddedRanks m e rank R
  arr : ∀ j<m, s.mem (n^13+j)=(indexCell n (e j)).val
  ranks : ∀ j ≤ m+1, s.mem (n^14+j)=R j

end XYSort.RAM.Endpt.Build
end

-- Solutions.BothGrids
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie Finset
variable {n a q m : ℕ} {s z : Data} {S : Finset (Cell n)}
  {e : ℕ → Cell n} {R : ℕ → ℕ} {A B : Fin n → ℕ} {b : Bool}
  {P : Program} {rank f : Cell n → ℕ}
def grids := Cmd.seq (putGrid false) (putGrid true)

end XYSort.RAM.Endpt.Build
end

-- Solutions.TreeGenCount
section
namespace XYSort.RAM.WT.TG
open MS Finset
def countRead : List Prim :=
  [.bin 2 .sub 4 1,.bin 2 .add 22 2,.load 3 2,.bin 3 .div 3 8]

def countCheck : Cmd :=
  .ifLE 3 7 (.ifLE 7 3 (.bin 5 .add 5 1) .skip) .skip

def countBody := Cmd.seq (straight countRead) countCheck

def countCmd := rangeLoop 4 23 1 countBody

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenProbe
section
namespace XYSort.RAM.WT.TG
open MS Finset
def probeList : List Prim :=
  [.bin 2 .sub 18 1,.bin 11 .div 2 23,.bin 3 .rem 2 23,.bin 3 .add 22 3,.load 10 3,
   .bin 8 .shl 1 11,.bin 7 .div 10 8,.bin 6 .mul 11 14,.bin 6 .add 6 10,
   .const 5 0,.const 4 1]

def takeList : List Prim :=
  [.bin 17 .add 6 9,.bin 16 .mul 7 8,.bin 15 .add 16 8]

def testCmd : Cmd := .ifLE 23 5 (.ifLE 5 13 (.ifLE 6 17 (straight takeList) .skip) .skip) .skip

def probeCmd : Cmd := .seq (straight probeList)
  (.seq countCmd (.seq (.bin 5 .mul 12 5) testCmd))

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenNode
section
namespace XYSort.RAM.WT.TG
open MS Finset
def setupList : List Prim :=
  [.const 12 3,.bin 13 .add 23 23,.bin 14 .add 24 1,.bin 17 .mul 25 14,
   .const 18 1,.bin 19 .mul 25 23]

def mainCmd := Cmd.seq (straight setupList) (rangeLoop 18 19 1 probeCmd)

def emptyList : List Prim := [.bin 16 .add 24 1,.const 15 0]

def singleList : List Prim := [.load 16 22,.const 15 0]

def genCmd : Cmd := .ifLE 23 9 (straight emptyList)
  (.ifLE 23 1 (straight singleList) mainCmd)

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenFilter
section
namespace XYSort.RAM.WT.TG
open MS Finset
def pushList : List Prim := [.bin 5 .add 29 3,.store 5 4,.bin 3 .add 3 1]

def pushCmd := straight pushList

def selectCmd : Cmd :=
  .ifLE 27 9 .skip
    (.ifLE 27 4 (.ifLE 28 9 pushCmd (.ifLE 28 1 .skip pushCmd))
      (.ifLE 26 4 (.ifLE 28 9 .skip (.ifLE 28 1 pushCmd .skip))
        (.ifLE 28 9 pushCmd .skip)))

def fetchList : List Prim := [.bin 4 .sub 2 1,.bin 4 .add 22 4,.load 4 4]

def filterBody := Cmd.seq (straight fetchList) selectCmd

def filterCmd := rangeLoop 2 23 1 filterBody

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenRow
section
namespace XYSort.RAM.WT.TG
open MS Finset
def rowInit : List Prim :=
  [.bin 20 .mul 34 31,.bin 20 .add 30 20,.bin 29 .add 20 1,
   .bin 7 .sub 34 1,.const 8 3,.bin 28 .rem 7 8,.bin 7 .div 7 8,
   .bin 22 .mul 7 31,.bin 22 .add 30 22,.load 23 22,.bin 22 .add 22 1,
   .bin 7 .add 7 7,.bin 7 .add 59 7,.load 26 7,.bin 7 .add 7 1,.load 27 7,
   .const 2 1,.const 3 0]

def rowCmd := Cmd.seq (straight rowInit) (.seq filterCmd (.store 20 3))

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenStore
section
namespace XYSort.RAM.WT.TG
open MS Finset
def readList : List Prim :=
  [.bin 22 .mul 34 31,.bin 22 .add 30 22,.load 23 22,.bin 22 .add 22 1]

def installList : List Prim :=
  [.bin 2 .add 34 34,.bin 2 .add 59 2,.store 2 16,.bin 2 .add 2 1,.store 2 15]

def installCmd := Cmd.seq (straight readList) (.seq genCmd (straight installList))

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenStep
section
namespace XYSort.RAM.WT.TG
open MS Finset
def prepareCmd := Cmd.ifLE 34 9 .skip rowCmd

def stepCmd := Cmd.seq prepareCmd installCmd

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenPower
section
namespace XYSort.RAM.WT.TG
open MS
def powInit : List Prim := [.const 35 3,.const 33 1,.const 32 3]

def powFinish : List Prim := [.bin 35 .sub 35 1,.const 34 0]

def powerCmd := Cmd.seq (straight powInit)
  (.seq (rangeLoop 33 39 1 (.bin 35 .mul 35 32)) (straight powFinish))

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGen
section
namespace XYSort.RAM.WT.TG
open MS Finset
def treeCmd := Cmd.seq powerCmd (rangeLoop 34 35 1 stepCmd)

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenStart
section
namespace XYSort.RAM.WT.TG
open MS Finset
def startList : List Prim := [.load 1 30,.const 3 1]

def startFinish : List Prim :=
  [.bin 31 .add 1 3,.const 1 1,.bin 39 .add 5 5,.bin 39 .add 39 1]

def startCmd := Cmd.seq (straight startList) (.seq logSetup (straight startFinish))

def buildCmd := Cmd.seq startCmd treeCmd

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenLayout
section
namespace XYSort.RAM.WT.TG
open MS Finset Filter Endpt
variable {n a g i j p : ℕ}
def setupDir (col : Bool) : List Prim :=
  [.bin 2 .sub 52 1,.bin 3 .sub 24 1,.bin 3 .sub 3 1,.bin 3 .mul 2 3,.bin 26 .add 51 3,
   .bin 4 .mul 0 0,.bin 4 .mul 4 4,.bin 4 .mul 4 0,.bin 4 .mul 2 4,
   .bin 5 .add 0 0,.bin 59 .add (dir col) 5,.bin 59 .add 59 4,.bin 30 .add 59 5,
   .bin 53 .add 2 2,.bin 53 .add (dir col) 53]

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenBlock
section
namespace XYSort.RAM.WT.TG
open MS Finset Filter Endpt
def blockCmd (cmd : Cmd) := Cmd.seq cmd buildCmd

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenGuide
section
namespace XYSort.RAM.WT.TG
open MS Finset Endpt
def headerList : List Prim := [.store 53 39,.bin 2 .add 53 1,.store 2 59]

def entryCmd (col : Bool) (cmd : Cmd) := Cmd.seq (straight (setupDir col))
  (.seq (blockCmd cmd) (straight headerList))

end XYSort.RAM.WT.TG
end

-- Solutions.ChoicesPush
section
namespace XYSort.RAM.WT.TG
open Finset MS Freq
def saveKey : List Prim :=
  [.bin 2 .add 22 23,.store 2 7,.bin 3 .add 23 1,.store 30 3]

def pushKey := Cmd.seq countCmd (.ifLE 5 9 (straight saveKey) .skip)

end XYSort.RAM.WT.TG
end

-- Solutions.ChoicesFetch
section
namespace XYSort.RAM.WT.TG
open Finset Trie MS Freq
def fetchOps : List Prim :=
  [.bin 2 .sub 20 1,.bin 3 .rem 2 19,.bin 3 .add 3 1,.bin 3 .add 26 3,.load 3 3,
   .bin 2 .div 2 19,.bin 4 .rem 2 18,.bin 4 .add 4 1,.bin 4 .add 3 4,
   .bin 7 .sub 24 4,.bin 2 .div 2 18,.bin 2 .shl 1 2,.bin 7 .div 7 2,.bin 7 .mul 7 2,
   .const 4 1,.const 5 0,.const 8 1,.load 23 30]

end XYSort.RAM.WT.TG
end

-- Solutions.ChoicesLoop
section
namespace XYSort.RAM.WT.TG
open Finset Trie MS Freq
def choiceInit : List Prim :=
  [.const 18 3,.load 19 26,.const 20 1,.bin 21 .add 25 1,
   .bin 21 .mul 21 18,.bin 21 .mul 21 19,.bin 22 .add 30 1,.store 30 9]

def choiceBody := Cmd.seq (straight fetchOps) pushKey

def choicesCmd := Cmd.seq (straight choiceInit) (rangeLoop 20 21 1 choiceBody)

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenDirectory
section
namespace XYSort.RAM.WT.TG
open MS Finset Filter Endpt
def directoryCmd (col : Bool) :=
  Cmd.seq (.const 52 1) (rangeLoop 52 0 1 (entryCmd col choicesCmd))

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenHeight
section
namespace XYSort.RAM.WT.TG
open MS Endpt Filter
def heightStart : List Prim :=
  [.bin 24 .add 24 1,.bin 24 .add 24 1,.bin 1 .add 24 1,.const 3 1]

def heightFinish : List Prim := [.const 1 1,.bin 25 .add 5 9]

def heightCmd := Cmd.seq (straight heightStart) (.seq logSetup (straight heightFinish))

def atCmd (col : Bool) (u v : ℕ) := Cmd.seq (Freq.power 51 u)
  (.seq (Freq.power (dir col) v) (directoryCmd col))

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenBoth
section
namespace XYSort.RAM.WT.TG
open MS Endpt Filter Finset
def bothCmd := Cmd.seq heightCmd (.seq (atCmd false 8 11) (atCmd true 10 12))

end XYSort.RAM.WT.TG
end

-- Solutions.IndexScaleStart
section
namespace XYSort.RAM.WT.Freq
open Bucket Endpt Filter
variable {n : ℕ}
def sampleOps : List Prim :=
  [.bin 2 .mul 0 0, .bin 3 .add 2 1,
   .bin 4 .mul 45 45, .bin 5 .mul 4 4, .bin 6 .mul 5 5,
   .bin 68 .div 3 6, .const 69 4, .bin 69 .mul 69 2, .bin 69 .add 1 69,
   .bin 70 .mul 2 2, .bin 70 .mul 70 2]

def thresholdOps : List Prim :=
  [.bin 2 .mul 45 45, .bin 3 .mul 2 2, .bin 4 .mul 3 3, .bin 5 .mul 4 4,
   .bin 6 .mul 5 3, .bin 7 .mul 6 6, .const 8 4, .bin 8 .mul 8 7,
   .bin 25 .sub 0 1, .bin 25 .div 25 8, .bin 25 .add 25 1,
   .const 8 2, .bin 24 .sub 47 8]

def lengthOps : List Prim :=
  [.bin 26 .add 69 9, .bin 27 .add 70 9, .bin 80 .add 68 9,
   .bin 2 .mul 45 45, .bin 2 .mul 2 2, .const 3 18, .bin 28 .mul 3 2,
   .const 3 3, .bin 28 .add 28 3, .bin 29 .mul 68 28]

def startCmd : Cmd :=
  .seq (straight sampleOps)
    (.seq recordCmd (.seq (straight thresholdOps) (straight lengthOps)))

end XYSort.RAM.WT.Freq
end

-- Solutions.LinePass
section
namespace XYSort.RAM.WT.Freq
open MS Endpt Filter
def linesCmd := Cmd.seq startCmd (.seq (scanAt 7 false) (scanAt 9 true))

end XYSort.RAM.WT.Freq
end

-- Solutions.TreeGenLines
section
namespace XYSort.RAM.WT.TG
open MS Endpt Filter
def guidesCmd := Cmd.seq Freq.linesCmd bothCmd

end XYSort.RAM.WT.TG
end

-- Solutions.RankPass
section
namespace XYSort.RAM.Endpt
open MS WT Filter
def TableBuilder (cmd : Cmd) (K : ℕ) :=
  ClockSafe cmd ∧ ClockDeterministic cmd ∧
  ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70≤P.factor →
    ∀ (X Y : Fin n → ℝ) {d : ℕ} [NeZero d] (x : Cell n → Fin d) (A B : Fin n → ℤ),
    Model X Y x A B → Trie.ValueCosts x (trueRank X Y) A B →
    ∀ (tape : ℕ → Fin (radix P n)) (s : Data) (a q : ℕ), a ≤ n^5 → 1+53*n^2 ≤ a → Blank n s →
      Locate.Sample X Y x s (1+4*n^2) → WT.Ready s a q (toListNat A) (toListNat B) →
      ∃ t ≤ K*budget n, ∃ z, Exec P X Y tape cmd s t z ∧ Catalog X Y x A B a q z

end XYSort.RAM.Endpt
end

-- Solutions.TablePass
section
namespace XYSort.RAM.Endpt.Build
open MS WT Filter
variable {n d : ℕ} [NeZero d]
def SortSpec (order : Cmd) :=
  ClockSafe order ∧ ClockDeterministic order ∧
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) {d : ℕ} [NeZero d]
    (x : Cell n → Fin d) (A B : Fin n → ℤ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a q : ℕ), 120000000 ≤ n → 70 ≤ P.factor → modelBits n+3 ≤ n^2 →
    Model X Y x A B → a ≤ n^5 → WT.Ready s a q (toListNat A) (toListNat B) →
    Locate.Sample X Y x s (1+4*n^2) → s.reg 80=sampleSize x →
    ∃ t ≤ 20000*n^2, ∃ z, Exec P X Y tape order s t z ∧
      (∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤50 ∨ 80≤j → z.reg j=s.reg j) ∧
      (∀ i, i<n^13 ∨ n^16 ≤ i → z.mem i=s.mem i) ∧
      ∃ e R, SortedSample z (toListNat A) (toListNat B) (chosenCells x)
        (sampleRank x (trueRank X Y)) a q (sampleSize x) e R

def construct (order : Cmd) := Cmd.seq TG.guidesCmd (.seq order grids)

end XYSort.RAM.Endpt.Build
end

-- Solutions.LightMachine
section
namespace XYSort.RAM.Request
open MS Endpt
set_option exponentiation.threshold 1100
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def pack : List Prim := [
  .bin 6 .add 5 1,.bin 6 .add 6 6,.bin 6 .add 6 1,.bin 5 .mul 6 5,.bin 5 .sub 5 1,
  .bin 6 .mul 0 0,.bin 2 .mul 6 6,.bin 15 .mul 6 0,.bin 18 .add 6 6,.bin 16 .add 1 18,
  .bin 17 .add 16 18,.bin 18 .add 15 18,.bin 19 .add 18 6,.const 20 1]

end XYSort.RAM.Request
end

-- Solutions.LightJoint
section
namespace XYSort.RAM.Request
open Finset
open scoped Classical
variable {n : ℕ}
def spareSlot (n : ℕ) (i : Fin (spare n)) : Fin (n^2) :=
  ⟨n^2/2+i.val,by have h := i.isLt; unfold spare at h;omega⟩

def tail (U : Program) (w : Words U n (n^2)) : Words U n (spare n) := w ∘ spareSlot n

end XYSort.RAM.Request
end

-- Solutions.LightInterface
section
namespace XYSort.RAM.Request
open MS Endpt Gap Cross Signed Finset Filter
variable {n M K : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
structure SystemInput (U : Program) (s : Data) (v : Words U n (spare n))
    (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n) (T : RoundTape n) : Prop where
  base : Base n s
  len : s.reg 32=sampleLength n
  scale : s.reg 33=scales n
  count : s.reg 34=M
  src : Links s tag P Q
  seeds : ∀ i : Fin (spare n), s.mem (n^4+(n^2/2+i.val))=(v i).val
  free : ∀ j, 14*n^5 ≤ j → s.mem j=0
  useful : Useful tag P Q T
  marks : ∀ i : Fin M, s.mem (12*n^5+i.val)≤1
  raw : ∃ w : Words U n (n^2), ∃ hs : Request.count n * (2*n) ≤ n^2,
    Loaded (U:=U) s w ∧ tail U w = v ∧ drawn (U:=U) hs w = T
  canonical : ∃ (K : ℕ) (B : Batches tag P Q (lightR n) K) (D : HeavyData n M K) (hn : 0<n),
    Batch.Out s B ∧ Propose.Locked B D ∧ HeavyOK tag P Q (lightR n) D ∧ Propose.Ready s tag P Q D T ∧
      ForestAt s tag P Q T D hn

end XYSort.RAM.Request
end

-- Solutions.PivotCompact
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Finset
open scoped Classical
variable {n M q p N : ℕ} {s v z : Data} {P : Finset (Fin M)}
def compactOps : List Prim := [.bin 2 .add 89 100,.load 2 2,.const 3 21,.bin 2 .div 2 3,
  .bin 4 .add 90 100,.bin 5 .add 91 102,.store 4 2,.store 5 100,.bin 102 .add 102 2]

def compactInit : List Prim := [.const 100 0,.bin 101 .sub 82 1,.const 102 0,.bin 103 .add 90 82]

def compact := Cmd.seq (straight compactInit)
  (.seq (rangeLoop 100 101 1 (straight compactOps)) (.store 103 102))

end XYSort.RAM.PJ
end

-- Solutions.CutTally
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N R : ℕ} {s a : Data} {W : ℕ → ℕ} {good : Finset (Fin M)} {bin : Fin M → ℕ}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
def Histogram (s : Data) (n N : ℕ) (W : ℕ → ℕ) (good : Finset (Fin M)) (bin : Fin M → ℕ) :=
  ∀ r<Hpar n, s.mem (hist n r)=(loss n N W good bin r).card ∧
    ∀ t : Fin M, s.mem (flag n r t.val)=if t∈loss n N W good bin r then 1 else 0

end XYSort.RAM.Cut
end

-- Solutions.CutMinimum
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N : ℕ} {s z : Data} {W : ℕ → ℕ} {good : Finset (Fin M)} {bin : Fin M → ℕ}
  {F : ℕ → ℕ}
def Optimal (n N : ℕ) (W : ℕ → ℕ) (good : Finset (Fin M)) (bin : Fin M → ℕ) (r : ℕ) :=
  r<Hpar n ∧ (∀ q<Hpar n, (loss n N W good bin r).card≤(loss n N W good bin q).card) ∧
    (loss n N W good bin r).card ≤ good.card * J n / Hpar n

end XYSort.RAM.Cut
end

-- Solutions.CutMachine
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N : ℕ} {s : Data} {P good : Finset (Fin M)} {w : P → ℕ}
  {bin : Fin M → ℕ} {V : ℕ → ℕ}
structure Result (s : Data) (n N : ℕ) (V : ℕ → ℕ) (good : Finset (Fin M)) (bin : Fin M → ℕ) : Prop where
  weights : ∀ i<N, s.mem (230*n^5+i)=V i
  tables : Tables s n N V
  data : Histogram s n N V good bin
  min : Optimal n N V good bin (s.reg 39)
  fixed : s.reg 39=period n N V good bin

end XYSort.RAM.Cut
end

-- Solutions.SignedRect
section
namespace XYSort.RAM.FP
open XYSort.Fast MS
def RectFree (x y p a r c : ℕ) :=
  ∀ (i : Fin x) (j : Fin y) (i' : Fin x) (j' : Fin y),
    (i,j)≠(i',j') → Apart (a+i.val*r+j.val*c) p (a+i'.val*r+j'.val*c) p

end XYSort.RAM.FP
end

-- Solutions.SignedGrid
section
namespace XYSort.RAM.FP
open MS
namespace Grid
variable {x y n : ℕ} {s z : Data}
def atCell (g : Grid) (i : Fin x) (j : Fin y) := g.a+i.val*g.r+j.val*g.c

abbrev Holds (g : Grid) (s : Data) (p : ℕ) (A : Matrix (Fin x) (Fin y) ℤ) := Rect s p g.a g.r g.c A

abbrev Free (g : Grid) (x y p : ℕ) := RectFree x y p g.a g.r g.c

def Args (g : Grid) (s : Data) (base : ℕ) :=
  s.reg base=g.a ∧ s.reg (base+1)=g.r ∧ s.reg (base+2)=g.c

end Grid
namespace Update
end Update
end XYSort.RAM.FP
end

-- Solutions.SchurIntegral
section
namespace XYSort.RAM.FP
open Matrix Projection Schur
noncomputable section
variable {ι κ ρ : Type}
def decode (b : ℕ) (A : Matrix ι κ ℤ) := A.map (fun x => (x:ℝ)/2^b)

def accumulate (k : ℕ) (A M : Matrix ι κ ℤ) := A + M.map (roundShift k)

variable [Fintype ι] [Fintype κ]
def complementZ (b : ℕ) (C : Matrix ι κ ℤ) (J : Matrix κ κ ℤ) (U : Matrix ι ι ℤ) :=
  accumulate (2*b-1) J (-(Cᵀ * (U*C)))

def combineZ (b : ℕ) (C : Matrix ι κ ℤ) (U : Matrix ι ι ℤ) (V : Matrix κ κ ℤ) :=
  let T := U*C
  let F := T*V
  fromBlocks (accumulate (4*b-1) U (F*Tᵀ)) ((-F).map (roundShift (2*b-1)))
    ((-(V*Tᵀ)).map (roundShift (2*b-1))) V

end
end XYSort.RAM.FP
end

-- Solutions.SchurNumerators
section
namespace XYSort.RAM.FP
open Matrix Projection Schur
noncomputable section
def scalarZ (b : ℕ) {n : ℕ} (A : SquareZ n) : SquareZ n :=
  (diagonal fun i => (decode b A i i)⁻¹).map fun x => round (x*2^b)

def recurseZ (b : ℕ) : (r n : ℕ) → SquareZ n → SquareZ n
  | 0,_,M => scalarZ b M
  | r+1,n,M =>
    if n ≤ 1 then scalarZ b M else
      let e := splitIndex n
      let W := reindex e e M
      let U := recurseZ b r (n/2) W.toBlocks₁₁
      let V := recurseZ b r (n-n/2) (complementZ b W.toBlocks₁₂ W.toBlocks₂₂ U)
      reindex e.symm e.symm (combineZ b W.toBlocks₁₂ U V)

end
end XYSort.RAM.FP
end

-- Solutions.SchurWindow
section
namespace XYSort.RAM.FP
open Matrix Schur
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {a b d g n r p : ℕ} {Λ s : ℝ} {M : SquareZ n}
def Window (b r : ℕ) {n : ℕ} (M : SquareZ n) : Prop :=
  0<b ∧ 0<n ∧ n≤2^r ∧ (decode b M).PosDef ∧
  ∃ (a d g : ℕ) (Λ s : ℝ), Safe Λ (gamma d b) a g ∧ r≤g ∧ n≤d ∧ 1≤s ∧
    (2:ℝ)^r*s≤Λ ∧ Λ≤2^b ∧ ‖decode b M‖≤s ∧ ‖(decode b M)⁻¹‖≤s

end
end XYSort.RAM.FP
end

-- Solutions.SchurStack
section
namespace XYSort.RAM.FP.Stack
open MS
def Cursor (s : Data) (l : Link) :=
  s.reg 120=l.tag ∧ s.reg 121=l.base ∧ s.reg 122=l.order

end XYSort.RAM.FP.Stack
end

-- Solutions.FastSlack
section
namespace XYSort.Fast
def factor (K : ℕ) := Nat.clog 2 (max (6*(2*K)^3) (scale K*(2*K)^2))

end XYSort.Fast
end

-- Solutions.SignedGridMul
section
namespace XYSort.RAM.FP.GridMul
open XYSort.Fast MS FM.Multi
structure Args (s : Data) (S : Scheme) (K d m x y z : ℕ) (a b o : Grid) (u : ℕ) : Prop where
  rd : s.reg 80=d
  rm : s.reg 81=m
  rx : s.reg 82=x
  ry : s.reg 83=y
  rz : s.reg 84=z
  rp : s.reg 85=K^m
  rl : s.reg 86=S.R^d*K^m
  ru : s.reg 87=u
  ra : a.Args s 88
  rb : b.Args s 91
  ro : o.Args s 94

structure Below (g : Grid) (x y p u N : ℕ) : Prop where
  row : g.r<N
  col : g.c<N
  endCell : ∀ (i : Fin x) (j : Fin y), g.a+i.val*g.r+j.val*g.c+p≤u

structure Room (S : Scheme) (K d m x y z : ℕ) (a b o : Grid) (u N : ℕ) : Prop where
  enough : Enough S K d m N
  hx : 0<x
  hy : 0<y
  hz : 0<z
  xb : x≤S.n^d
  yb : y≤S.n^d
  zb : z≤S.n^d
  left : Below a x y (K^m) u N
  right : Below b y z (K^m) u N
  out : Below o x z (K^m) u N
  free : o.Free x z (K^m)
  fit : u+size S K d m<N

end XYSort.RAM.FP.GridMul
end

-- Solutions.SchurViews
section
namespace XYSort.RAM.FP.Grid
open MS Schur Matrix
variable {n x y p l : ℕ} {g : Grid} {s : Data} {A : Matrix (Fin x) (Fin y) ℤ} {M : SquareZ n}
def right (g : Grid) (l : ℕ) : Grid := ⟨g.a+l*g.c,g.r,g.c⟩

def bottom (g : Grid) (l : ℕ) : Grid := ⟨g.a+l*g.r,g.r,g.c⟩

def corner (g : Grid) (l : ℕ) := (g.bottom l).right l

def row (a D p : ℕ) : Grid := ⟨a,D*p,p⟩

end XYSort.RAM.FP.Grid
end

-- Solutions.SchurArena
section
namespace XYSort.RAM.FP.Stack
open MS XYSort.Fast
namespace Arena
def width (C : Arena) := C.D*C.q

def grid (C : Arena) (a j : ℕ) := Grid.row (C.slot a j + 3) C.D C.q

def zeros (C : Arena) : Grid := ⟨C.zero,0,0⟩

structure Ready (C : Arena) (n : ℕ) (s : Data) : Prop where
  base : Base n s
  two : s.reg 123=2
  precision : s.reg 124=C.q
  exp : s.reg 125=C.m
  bits : s.reg 126=C.b
  delta : s.reg 127=C.step
  power : s.reg 128=C.B
  zero : s.reg 129=C.zero
  scratch : s.reg 130=C.scratch
  width : s.reg 131=C.width
  empty : Code s C.q C.zero 0

def Keep (C : Arena) (s z : Data) (a : ℕ) :=
  Stable s z 131 ∧ ∀ i, i<a ∨ C.limit ≤ i → z.mem i=s.mem i

end Arena
end XYSort.RAM.FP.Stack
end

-- Solutions.SchurTraversal
section
namespace XYSort.RAM.FP.Stack
open MS
variable {n r l t a i : ℕ} {s z v : Data} {C : Arena}
  {P : Program} {X Y : Fin n → ℝ} {B : Link} {M : SquareZ l}
structure Enter (C : Arena) (n : ℕ) (s : Data) (a l tag : ℕ) : Prop where
  ready : C.Ready n s
  cur : Cursor s ⟨tag,a,l⟩

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurRegisters
section
namespace XYSort.RAM.FP.Stack
open MS
def Reads (s : Data) (R i x : ℕ) := (i=9 ∨ 97 ≤ i) ∧ s.reg i=x ∧ x<R

variable {n R d i x : ℕ} {s z : Data} {src vals : List ℕ}
def Pins.read (p : Pins) (s : Data) (R : ℕ) (g : Grid) :=
  Reads s R p.a g.a ∧ Reads s R p.r g.r ∧ Reads s R p.c g.c

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurCalls
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n x y z l p k r a : ℕ} {g h o : Grid} {s v : Data}
structure Common (C : Arena) (s : Data) (R l : ℕ) : Prop where
  d : Reads s R 100 (C.d l)
  m : Reads s R 125 C.m
  q : Reads s R 124 C.q
  size : Reads s R 101 (C.S.R^(C.d l)*C.q)
  scratch : Reads s R 130 C.scratch

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurBank
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n x y z a l r j t R : ℕ} {s v : Data}
structure Bank (C : Arena) (R n a l : ℕ) (s : Data) : Prop where
  base : Base n s
  common : Common C s R l
  lo : Reads s R 102 (l/2)
  hi : Reads s R 103 (l-l/2)
  total : Reads s R 124 C.q
  blank : Reads s R 9 0
  short : Reads s R 107 (C.q-2*C.b)
  sh2 : Reads s R 106 (2*C.b-1)
  narrow : Reads s R 109 (C.q-4*C.b)
  sh4 : Reads s R 108 (4*C.b-1)
  col : Reads s R 131 C.width
  ptr : ∀ i, i≤8 → Reads s R (110+i) (C.slot a i+3)
  zero : zeroPins.read s R C.zeros
  empty : Code s C.q C.zero 0
  cross : (rowPins 97).read s R ((C.grid a 0).right (l/2))
  trailing : (rowPins 98).read s R ((C.grid a 0).corner (l/2))
  tr : (rowPins 99).read s R ((C.grid a 1).right (l/2))
  bl : (rowPins 104).read s R ((C.grid a 1).bottom (l/2))
  br : (rowPins 105).read s R ((C.grid a 1).corner (l/2))

end XYSort.RAM.FP.Stack
end

-- Solutions.WLSBoard
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {C : Arena} {n a l i j k p r u v : ℕ} {s z : Data} {R : ℕ} {A B O : SquareZ l}
structure Board (C : Arena) (R n a l : ℕ) (s : Data) : Prop where
  room : C.Room R a (Schur.depth l+2) l
  entry : Enter C n s a l 0
  bank : Bank C R n a l s
  pos : s.reg 132=a

abbrev Holds (C : Arena) (a i : ℕ) (s : Data) (A : SquareZ l) :=
  (C.grid a i).Holds s C.q A

end
end XYSort.RAM.FP.WLS
end

-- Solutions.LocalBits
section
namespace XYSort.RAM.Restore.Local
open MS FP
variable {n W w a d i : ℕ} {s z : Data} {x : ℤ}
def lowOps : List Prim := [.bin 4 .add 39 2,.load 4 4]

def highOps : List Prim := [.bin 4 .add 39 35,.bin 4 .sub 4 1,.load 4 4]

def digit := Cmd.ifLE 35 2 (straight highOps) (straight lowOps)

def extend := PJ.tabulate 80 65 digit

def clear := PJ.tabulate 80 66 (.const 4 0)

end XYSort.RAM.Restore.Local
end

-- Solutions.WLSInputSize
section
namespace XYSort.RAM.FP.WLS.Block
open Projection NormalSolve TrialParams Filter
noncomputable section
variable {m q n H B : ℕ} {D : ℝ} {active : Bool}
def WidthOK (n : ℕ) :=
  ∀ {m q H B D active}, Sizes n m q H D active → ell n≤B → B≤2*minorBits n D →
  (inputWidth n m B H:ℝ)≤(n:ℝ)^(8/10:ℝ) ∧ m*q*inputWidth n m B H≤n^2 ∧
  (active=false → (minorBits n D:ℝ)≤(n:ℝ)^(2/100:ℝ) →
    (inputWidth n m B H:ℝ)≤(n:ℝ)^(2/10:ℝ))

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.AllSuccess
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Filter
noncomputable section
set_option exponentiation.threshold 4000
variable {M n k q Q g w a : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
  {s z v : Data} {ids : Fin F.ℓ → ℕ} {U : Program} {P R : Fin M → IndexPair n}
structure Table (n : ℕ) (F : Family M) (ids : Fin F.ℓ → ℕ) (s : Data)
    (x : F.Assignment) (w : Fin F.ℓ → ℕ) : Prop where
  ptrs : ∀ i, let t := s.mem (325*n^5+i.val)
    327*n^5 ≤ t ∧ t+F.q i*w i ≤ 328*n^5 ∧
      ∀ j, Code s (w i) (t+j.val*w i) (x i j)
  width : ∀ i, s.mem (326*n^5+i.val)=w i
  find : ∀ i, s.mem (328*n^5+ids i)=i.val+1
  empty : ∀ b, b≤16*n → (¬∃ i,ids i=b) → s.mem (328*n^5+b)=0
  fits : ∀ i j, Fits (w i) (x i j)
  pos : ∀ i, 2≤w i
  total : (∑ i,w i)≤111000000*n*ell n
  each : ∀ i, (w i : ℝ)≤(n:ℝ)^(53/100:ℝ)

end
end XYSort.RAM.AllBlocks
end

-- Solutions.AllState
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Filter
noncomputable section
set_option exponentiation.threshold 4000
variable {M n k q Q g w a : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
  {s z v : Data} {ids : Fin F.ℓ → ℕ} {U : Program} {P R : Fin M → IndexPair n}
variable {N l : ℕ}
def Low (n : ℕ) (s z : Data) := ∀ j, j<320*n^5 → z.mem j=s.mem j

structure Final (n q k g Q N : ℕ) (s : Data) : Prop where
  base : Base n s
  dim : s.reg 160=q
  piv : s.reg 161=k
  gaps : s.reg 162=g
  wide : s.reg 163=Q
  log : s.reg 168=ell n
  bins : s.reg 172=N

end
end XYSort.RAM.AllBlocks
end

-- Solutions.PivotPrepare
section
namespace XYSort.RAM.PJ
open MS
variable {n M q : ℕ}
def prep0 : List Prim := [.bin 2 .mul 0 0,.bin 93 .mul 2 0,.bin 4 .mul 93 0,.bin 5 .mul 4 0,.const 6 2,.bin 97 .mul 6 0,.bin 7 .div 2 6,.bin 92 .add 4 7]

def prep1 : List Prim := [.bin 7 .mul 6 2,.bin 94 .add 1 7,.bin 7 .add 7 7,.bin 95 .add 1 7,.const 96 12,.bin 96 .mul 96 5]

def prep2 : List Prim := [.const 81 17,.bin 81 .mul 81 5,.bin 81 .add 81 97,.bin 81 .add 81 35,.load 81 81,.bin 82 .add 34 9]

def prep3 : List Prim := [.const 83 21,.bin 83 .mul 83 5,.const 84 22,.bin 84 .mul 84 5,.const 85 23,.bin 85 .mul 85 5,.const 86 24,.bin 86 .mul 86 5,.const 87 25,.bin 87 .mul 87 5]

def prep4 : List Prim := [.const 88 26,.bin 88 .mul 88 5,.const 89 27,.bin 89 .mul 89 5,.const 90 28,.bin 90 .mul 90 5,.const 91 29,.bin 91 .mul 91 5]

def prepare := Cmd.seq (straight prep0) (.seq (straight prep1) (.seq (straight prep2)
  (.seq (straight prep3) (straight prep4))))

end XYSort.RAM.PJ
end

-- Solutions.PivotRecovery
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Finset
open scoped Classical
def recoverCore (eval back : Cmd) :=
  Cmd.ifLE 81 9 .skip (.ifLE 82 9 .skip (.seq (voting eval back) compact))

def recovery (eval back : Cmd) :=
  Cmd.seq prepare (.seq (recoverCore eval back) (.bin 34 .add 82 9))

end XYSort.RAM.PJ
end

-- Solutions.AuxQuery
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Auxiliary
open scoped Classical
variable {n r t k K : ℕ} {s z : Data} {I : Type} [NeZero r]
  {E : Edges n r} {e : ℕ → I → ℤ}
def read : List Prim :=
  [.bin 23 .sub 26 1,.bin 23 .add 29 23,.bin 3 .add 23 23,.bin 3 .add 24 3,
   .load 21 3,.bin 3 .add 3 1,.load 22 3]

def update := Cmd.ifLE 2 9 (.ifLE 27 9 (.bin 27 .add 26 9) .skip) .skip

def checkOne := Cmd.seq (straight read) (.seq UF.test update)

def testAll := Cmd.seq (.const 27 0) (.seq (.const 26 1) (rangeLoop 26 31 1 checkOne))

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxPush
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Auxiliary
open scoped Classical
variable {n r t k K : ℕ} {s z : Data} {I : Type} [NeZero r]
  {E : Edges n r} {e : ℕ → I → ℤ}
def coerceEdge := Cmd.ifLE 1 27 (.bin 22 .add 21 9) .skip

def saveOps : List Prim :=
  [.bin 3 .add 23 23,.bin 3 .add 25 3,.store 3 21,.bin 3 .add 3 1,.store 3 22]

def addOne := Cmd.seq (straight read) (.seq coerceEdge (.seq (straight saveOps) UF.insertEdge))

def addAll := Cmd.seq (.const 26 1) (rangeLoop 26 31 1 addOne)

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxScan
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Auxiliary
variable {n r t K : ℕ} {s z : Data} {I : Type} [NeZero r]
  {E : Edges n r} {e : ℕ → I → ℤ}
def saveMark : List Prim :=
  [.bin 2 .sub 28 1,.bin 2 .add 30 2,.store 2 27,.bin 29 .add 29 31]

def pass := Cmd.seq testAll (.seq addAll (straight saveMark))

def process := rangeLoop 28 35 1 pass

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxFetch
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross
variable {n M K t : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n} {B : Batches tag P Q (lightR n) K}
def fetch : List Prim :=
  [.bin 2 .sub 25 1,.bin 3 .div 2 31,.bin 3 .add 27 3,.load 3 3,
   .bin 26 .div 3 21,.bin 4 .mul 0 0,.bin 3 .mul 3 4,.bin 3 .add 28 3,
   .bin 2 .rem 2 31,.bin 3 .add 3 2,.load 20 3,.bin 20 .add 1 20]

def splitSide : List Prim := [.const 2 2,.bin 3 .div 26 2,.bin 4 .rem 26 2]

def coord (j u v : ℕ) := Cmd.ifLE 1 j (.seq (.bin v .rem u 0) (.bin v .add 0 v)) (.bin v .div u 0)

def coords := Cmd.seq (straight splitSide) (.seq (coord 3 16 5) (coord 4 17 6))

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxRaw
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross
variable {n M K t : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n} {B : Batches tag P Q (lightR n) K}
    {E : Edges n (lightR n)}
def putOps : List Prim :=
  [.bin 2 .sub 25 1,.bin 2 .add 2 2,.bin 2 .add 29 2,.store 2 5,.bin 2 .add 2 1,.store 2 6]

def makeOne := Cmd.seq (straight fetch) (.seq (straight Batch.loadOps) (.seq coords (straight putOps)))

def generate := rangeLoop 25 30 1 makeOne

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxSetup
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross
variable {n K : ℕ} {s : Data}
def rootOps : List Prim := [.const 31 0,.const 2 0,.bin 3 .sub 0 1]

def rootStep := Cmd.seq (.bin 31 .add 31 1) (.bin 2 .mul 31 31)

def root := Cmd.seq (straight rootOps) (.whileLE 2 3 rootStep)

def layoutOps : List Prim :=
  [.const 25 1,.const 2 2,.const 3 3,.const 4 4,.const 5 14,.const 6 21,
   .bin 7 .mul 0 0,.bin 21 .mul 7 0,.bin 8 .mul 21 0,.bin 10 .mul 8 0,
   .bin 22 .mul 6 7,.bin 22 .add 1 22,.bin 23 .mul 2 7,.bin 23 .add 1 23,
   .bin 24 .mul 4 7,.bin 24 .add 1 24,.bin 27 .mul 3 8,.bin 28 .mul 4 8,
   .bin 29 .mul 5 10,.bin 30 .mul 31 35]

def initOps : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.const 3 18,
   .bin 20 .mul 3 2,.const 3 4,.bin 21 .mul 3 0,.const 3 14,.bin 24 .mul 3 2,
   .const 3 15,.bin 25 .mul 3 2,.const 28 1,.const 29 0,.const 3 16,.bin 30 .mul 3 2]

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxMachine
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross
variable {n M K : ℕ} {s z : Data} {I : Type} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n} {B : Batches tag P Q (lightR n) K}
    {E : Edges n (lightR n)}
def start := Cmd.seq root (.seq (straight layoutOps) generate)

def finish := Cmd.seq (straight initOps) (.seq UF.init process)

def build := Cmd.seq start finish

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceSelect
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
variable {n : ℕ} {A : Program} {s z : Data}
def selectOps : List Prim :=
  [.bin 12 .mul 7 3,.bin 12 .add 2 12,.bin 13 .sub 17 1,.bin 12 .add 12 13,
   .load 13 12,.bin 13 .rem 13 4]

def selectOne := Cmd.seq (straight selectOps) Request.mark

def selectAll := Cmd.seq (.const 8 0) (.seq (.const 7 0) (rangeLoop 7 5 1 selectOne))

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceLookup
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
variable {n K M : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
def probeOps : List Prim :=
  [.bin 13 .sub 17 1,.bin 13 .sub 13 3,.bin 13 .add 15 13,.load 13 13,.const 8 0]

def probe := Cmd.seq (straight probeOps) Request.mark

def lookup := Cmd.ifLE 17 3 selectAll probe

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceWrite
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
variable {n K M t : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n} {S : Finset (Source n K)}
def addressOps : List Prim := [.bin 13 .sub 17 1,.bin 13 .add 16 13]

def saveOne := Cmd.ifLE 1 8 (.seq (.bin 18 .add 18 1) (.store 13 18)) (.store 13 9)

def writeOne := Cmd.seq (straight addressOps) saveOne

def enter := Cmd.seq lookup writeOne

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceSweep
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
variable {n K M : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
def sourceOps : List Prim :=
  [.bin 15 .mul 2 0,.const 16 17,.bin 16 .mul 16 15,.const 19 16,
   .bin 15 .mul 19 15,.const 17 1,.const 18 0,.bin 19 .add 3 35]

def saveSize := Cmd.seq (.bin 19 .add 16 19) (.store 19 18)

def enumerate := Cmd.seq (straight sourceOps) (.seq (rangeLoop 17 19 1 enter) saveSize)

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceMachine
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K}
def parameters := Cmd.seq Request.root (.seq Request.denCmd
  (.seq Request.logCmd (straight Request.pack)))

def nameSources := Cmd.seq parameters enumerate

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceFront
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (Request.spare n)}
def prepare := Cmd.seq build nameSources

end XYSort.RAM.Gap.Aux
end

-- Solutions.OperatorSetup
section
namespace XYSort.RAM.Gap.OpMap
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
def cacheOps : List Prim :=
  [.bin 50 .add 31 9, .bin 51 .add 32 9, .bin 52 .add 33 9, .bin 53 .add 34 9,
   .bin 54 .add 35 9,.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,
   .const 3 17,.bin 3 .mul 3 2,.bin 4 .add 0 0,.bin 3 .add 3 4,.bin 3 .add 3 35,
   .load 49 3]

def restoreOps : List Prim :=
  [.bin 31 .add 50 9, .bin 32 .add 51 9, .bin 33 .add 52 9, .bin 34 .add 53 9,
   .bin 35 .add 54 9,.bin 29 .mul 31 35]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.OperatorLayers
section
namespace XYSort.RAM.Gap.OpMap
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
def auxStage := Cmd.seq (straight setupAux) (compileLayer (straight produceAux))

def mainStage := Cmd.seq (straight setupMain) (compileLayer produce)

end XYSort.RAM.Gap.OpMap
end

-- Solutions.OperatorFront
section
namespace XYSort.RAM.Gap.OpMap
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
def preprocess : Cmd := .seq Aux.prepare (.seq (straight cacheOps)
  (.seq auxStage (.seq mainStage (straight restoreOps))))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.GapMarkData
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
def Consult (s : Data) (n key : ℕ) (G : Finset (Fin M)) :=
  ∃ k < 4*n^2, s.mem (2*n^4+4*n^3+key)=k+1 ∧
    ((s.mem (Aux.marks n+k)=0 ∧ G=∅) ∨
      ∃ (w : Fin (lightR n)) (i : Fin M), s.mem (Aux.marks n+k)=w.val+1 ∧
        s.mem (3*n^4+k)=key ∧ s.mem (4*n^4+key*n^2+w.val)=i.val ∧ G={i})

structure Report (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (ξ : Fin M → Finset (Fin M)) : Prop where
  links : Links s tag P Q
  hints : Propose.Hints s tag P Q D
  choose : ∀ i, (LightAt tag P Q (lightR n) i ∧ ξ i=∅) ∨
      (¬LightAt tag P Q (lightR n) i ∧ Consult s n (Batch.key tag P Q (i,D.b i,D.c i)) (ξ i))
  sparse : ∀ i, (ξ i).card ≤ 1
  clean : ∀ i, ¬LightAt tag P Q (lightR n) i →
    ∀ j, j∉D.G → j∉ξ i → D.e i (.inr j)=0

noncomputable def supplement (ξ : Fin M → Finset (Fin M)) (t : ℕ) : Finset (Fin M) :=
  if h : t/4<M then {⟨t/4,h⟩} ∪ ξ ⟨t/4,h⟩ else ∅

noncomputable def tickets (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) :=
  let p := proposals tag P Q D T
  Forest.kept (left hp p) (right hp p) (fun k => (Cross.step hp p k).z) (4*M)

end XYSort.RAM.Gap.Highlight
end

-- Solutions.GapMarkWrite
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
def stamp : List Prim := [.bin 2 .add 48 19,.store 2 1]

def occ : List Prim :=
  [.bin 4 .mul 0 0,.bin 5 .mul 4 4,.const 6 3,.bin 6 .mul 6 5,
   .bin 6 .add 6 2,.load 6 6,.bin 6 .mul 6 4,.const 7 4,.bin 7 .mul 7 5,
   .bin 7 .add 7 6,.bin 7 .add 7 3,.load 19 7]

def send := Cmd.seq (straight occ) (straight stamp)

def splitAux : List Prim := [.bin 2 .div 47 36,.bin 3 .rem 47 36]

def auxSend := Cmd.seq (straight splitAux) send

def consult := Cmd.seq (straight loadKey)
  (.ifLE 3 9 .skip (.seq (.bin 3 .sub 3 1) send))

end XYSort.RAM.Gap.Highlight
end

-- Solutions.GapMarkBody
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
def extra := Cmd.ifLE 8 9 .skip (.seq keyChoice consult)

def primarySend := Cmd.seq (straight splitTicket) (.seq (straight Batch.loadOps)
  (.seq (straight hints) (.seq (straight stamp) extra)))

end XYSort.RAM.Gap.Highlight
end

-- Solutions.GapMarkLoop
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
variable {a i m : ℕ} {l r : ℕ → Vertex n} {e : ℕ → MixedCoord n M K → ℤ}
    {cmd : Cmd} {L : ℕ → Finset (Fin M)}
def peek : List Prim :=
  [.const 2 4,.bin 3 .mul 2 43,.bin 3 .add 45 3,.load 4 3,
    .const 2 2,.bin 3 .add 3 2,.load 47 3]

def visit (cmd : Cmd) := Cmd.seq (straight peek) (.ifLE 4 43 (.ifLE 43 4 .skip cmd) cmd)

end XYSort.RAM.Gap.Highlight
end

-- Solutions.GapMarkPass
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
variable {y : Data} {a i m : ℕ} {l r : ℕ → Vertex n} {e : ℕ → MixedCoord n M K → ℤ}
    {cmd : Cmd} {L : ℕ → Finset (Fin M)}
def beginOps : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.const 3 216,.bin 48 .mul 3 2,.bin 36 .add 50 9]

def beginAll := Cmd.seq (straight beginOps) configure

def selectOps (c : ℕ) : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.const 3 c,.bin 45 .mul 3 2,
   .const 3 4,.bin 44 .mul 3 0,.bin 44 .sub 44 1,.const 43 0]

def scan (c : ℕ) (cmd : Cmd) :=
  Cmd.seq (straight (selectOps c)) (rangeLoop 43 44 1 (visit cmd))

def auxScan := Cmd.ifLE 54 9 .skip (scan 18 auxSend)

def primaryScan := scan 11 primarySend

end XYSort.RAM.Gap.Highlight
end

-- Solutions.GapMarkFront
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
def markAll := Cmd.seq (straight cacheOps)
  (.seq beginAll (.seq auxScan (.seq primaryScan (straight restoreOps))))

def prepare := Cmd.seq preprocess markAll

end XYSort.RAM.Gap.Highlight
end

-- Solutions.BlockDrawJoint
section
namespace XYSort.RAM.BlockDraw
open Finset
open scoped Classical
variable {n : ℕ}
def middle (n : ℕ) := cut n-n^2/2

def midSlot (n : ℕ) (i : Fin (middle n)) : Fin (Request.spare n) :=
  ⟨i.val,by have := i.isLt;unfold middle cut at this; unfold Request.spare;omega⟩

def lastSlot (n : ℕ) (i : Fin (capacity n)) : Fin (Request.spare n) :=
  ⟨middle n+i.val,by
    have := i.isLt;unfold capacity cut at this;unfold middle cut Request.spare;omega⟩

def prior (U : Program) (v : Words U n (Request.spare n)) : Words U n (middle n) :=
  v ∘ midSlot n

def suffix (U : Program) (v : Words U n (Request.spare n)) : Coins U n := v ∘ lastSlot n

end XYSort.RAM.BlockDraw
end

-- Solutions.Recovered
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
def metaOps : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.const 3 20,.bin 2 .mul 3 2,
   .store 2 35,.bin 2 .add 2 1,.store 2 31,.bin 2 .add 2 1,.store 2 49,
   .bin 2 .add 2 1,.store 2 34]

def qreadOps : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.const 3 17,.bin 3 .mul 3 2,
   .bin 4 .add 0 0,.bin 3 .add 3 4,.bin 3 .add 3 35,.load 49 3]

def prepareMeta := Cmd.seq Highlight.prepare (.seq (straight qreadOps) (straight metaOps))

def findPivots := Cmd.seq prepareMeta (PJ.recovery OpMap.forward OpMap.reverse)

end XYSort.RAM.Request
end

-- Solutions.RecoveryRun
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
noncomputable def dates (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) (ξ : Fin M → Finset (Fin M)) :=
  D.G ∪ (Highlight.tickets tag P Q D T hp).biUnion (Highlight.supplement ξ)

def pivotSlot (hn : 200≤n) (i : Fin (40*n)) : Fin (BlockDraw.middle n) :=
  ⟨i.val,by
    have h : 200*n≤n^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ hn
    unfold BlockDraw.middle BlockDraw.cut;omega⟩

def pivotSeed (U : Program) (hn : 200≤n) (x : Words U n (BlockDraw.middle n)) :
    Seed n (radix U n) := x ∘ pivotSlot hn

end XYSort.RAM.Request
end

-- Solutions.GramToPlan
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
def PlanFrame (n : ℕ) (s z : Data) :=
  ∀ j, j<24*n^5 ∨ (26*n^5≤j ∧ j<100*n^5) ∨ (102*n^5≤j ∧ j<214*n^5) ∨
    (215*n^5≤j ∧ j<217*n^5) ∨ (236*n^5≤j ∧ j<300*n^5) ∨
    (302*n^5≤j ∧ j<312*n^5) → z.mem j=s.mem j

structure Planned (S : Fast.Scheme) (H : ℕ) (s z : Data) (tag : Fin M → Fin (matchingCount n))
    (P Q : Fin M → IndexPair n) (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n)
    (G J : Finset (Fin M)) (α : Fin M → Fin M → ℚ) (L : Bins.Layout (Bins.enumTimes (G∪J)) δ) : Prop where
  base : Base n z
  rows : z.reg 34=M
  per : z.reg 37=Hpar n
  log : z.reg 38=ell n
  frame : PlanFrame n s z
  keep : SavedGram S H z tag P Q D T hp J
  built : Bins.Built n z L
  rep : Bins.Reps n z L (reps n L)
  result : Cut.Result z n L.N (Cut.W L.bin (formWeights tag P Q D T hp J))
    (goodRows tag P Q D T hp) L.bin
  valid : Valid (scheme n L α (formWeights tag P Q D T hp J) (goodRows tag P Q D T hp))
    n (Hpar n) (digitDepth n) digitRounds (goodRows tag P Q D T hp) Subtype.val
    (inputs tag P Q D T hp) (compactGaps P Q (transforms tag P Q D T hp) (G∪J))

end
end XYSort.RAM.Request
end

-- Solutions.PColSession
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data}
def Retain (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ j=34 ∨ j=35 ∨ j=38 ∨ j=81 ∨ j=140 ∨
  j=141 ∨ j=147 ∨ 152≤j → z.reg j=s.reg j

end XYSort.RAM.PCols
end

-- Solutions.PColBuild
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
def FrameOut (n : ℕ) (s z : Data) := ∀ j<n^6, (j<24*n^5 ∨ 25*n^5≤j) →
  (j<100*n^5 ∨ 102*n^5≤j) → (j<260*n^5 ∨ 266*n^5≤j) →
  (j<310*n^5 ∨ 312*n^5≤j) → z.mem j=s.mem j

end XYSort.RAM.PCols
end

-- Solutions.RatioLayout
section
namespace XYSort.RAM.Ratio
open FP MS
structure Config where
  K : ℕ
  h : ℕ
  B : ℕ
  u : ℕ
  W : ℕ
  p : ℕ
  x : ℕ
  y : ℕ
  out : ℕ
  base : ℕ

namespace Config
def digits (C : Config) := 2*(C.h+C.B+C.u+5)+5

def d (C : Config) := Nat.clog C.K C.digits

def Q (C : Config) := C.K^C.d

def wide (C : Config) := (2*C.K)^C.d

def addr (C : Config) (j : ℕ) := C.base+j*C.Q

def tables (C : Config) := C.addr 14+3*C.wide

def stop (C : Config) := C.tables+2*((2*C.K)*(2*C.K))

structure Room (C : Config) (N : ℕ) : Prop where
  K : 2≤C.K
  source : C.h+2≤C.W
  dest : C.B+C.u+2≤C.p
  x : C.x+C.W≤C.base
  y : C.y+C.W≤C.base
  out : C.out+C.p≤C.base
  cap : C.stop<N
  space : 4*C.wide^3+2<N
  room : Fast.scale C.K^C.d*C.wide^2<N

def time (C : Config) := 2000*(C.Q+C.p+1)+2*DV.divCost C.K C.d

end Config
end XYSort.RAM.Ratio
end

-- Solutions.PColTrial
section
namespace XYSort.RAM.PCols
open MS FP Fast Finset Filter
open scoped Classical
variable {n K k q W M N : ℕ} {s z : Data} {D : Model n M k} {i : Fin D.F.ℓ}
def ratioRoom (n K N : ℕ) := ∀ C : Ratio.Config, C.K=K → C.h+2≤C.W → C.B+C.u+2≤C.p →
    (C.W:ℝ)≤(n:ℝ)^(4/5:ℝ) → (C.p:ℝ)≤(n:ℝ)^(4/5:ℝ) →
    C.x+C.W≤C.base → C.y+C.W≤C.base → C.out+C.p≤C.base → C.base+n<N →
    C.Room N ∧ C.stop≤C.base+n ∧ C.time≤perEntry n

namespace Trial
end Trial
end XYSort.RAM.PCols
end

-- Solutions.PackedInput
section
namespace XYSort.RAM.Packed
open MS
def width (n : ℕ) := 120000000*n

def base (n : ℕ) := 2^ell n

end XYSort.RAM.Packed
end

-- Solutions.RestoreStep
section
namespace XYSort.RAM.Restore
open FP MS Packed Finset
variable {n i t h b w a m r N : ℕ} {s z : Data} {x y : ℤ}
def scatterOps (neg : Bool) : List Prim :=
  [.bin 4 .add 22 2,.load 4 4,.bin 5 .add 23 2,.bin 6 .rem 5 168,
   .bin 4 .shl 4 6,.bin 5 .div 5 168,.bin 5 .add 70 5,.load 6 5,
   .bin 6 .add 6 (if neg then 74 else 9),.bin 6 (if neg then .sub else .add) 6 4,
   .bin 6 .rem 6 74,.store 5 6]

end XYSort.RAM.Restore
end

-- Solutions.RestoreScatter
section
namespace XYSort.RAM.Restore
open FP MS Packed Finset PJ
variable {n i t h b w a m r N : ℕ} {s z : Data} {x y : ℤ}
def scatterInit : List Prim := [.const 2 0,.bin 3 .sub 165 1,.bin 3 .sub 3 1]

def scatter := Cmd.seq (straight scatterInit)
  (.seq (rangeLoop 2 3 1 (straight (scatterOps false))) (straight (scatterOps true)))

end XYSort.RAM.Restore
end

-- Solutions.PackedNormalize
section
namespace XYSort.RAM.Packed
open Finset MS Gap.OpMap
variable {n h d k : ℕ} {s z : Data} {c : ℕ → ℤ} {x : ℤ}
def biasOps : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 65 .mul 2 2,
   .bin 2 .sub 73 1,.bin 66 .mul 65 2,.const 67 1]

def carryOps : List Prim :=
  [.bin 2 .sub 67 1,.bin 3 .add 70 2,.load 3 3,.bin 3 .add 3 65,.bin 3 .add 3 66,
   .bin 3 .rem 3 74,.bin 65 .div 3 73,.bin 3 .rem 3 73,.bin 2 .add 71 2,.store 2 3]

def normalize := Cmd.seq (straight biasOps) (rangeLoop 67 72 1 (straight carryOps))

end XYSort.RAM.Packed
end

-- Solutions.RestoreLayout
section
namespace XYSort.RAM.Restore
open FP MS Packed Finset
variable {n q k g N : ℕ} {s z : Data}
structure Config where
  K : ℕ
  d : ℕ
  Q : ℕ

namespace Config
def W (C : Config) := C.K^C.d

def wide (C : Config) := (2*C.K)^C.d

structure Room (C : Config) (n q k g N : ℕ) : Prop where
  hn : 120000000≤n
  hk : 2≤C.K
  hd : 0<C.d
  hp : 0<C.Q
  hw : 2≤C.W
  word : 2*n^12<N
  size : 4*C.wide^3+2<N
  room : Fast.scale C.K^C.d*C.wide^2<N
  mem : 345*n^5<N
  tiny : 3*C.wide+2*((2*C.K)*(2*C.K))+2*C.W≤n^5
  shape : k≤q ∧ q≤2*n ∧ g≤12*n
  tCap : q*k*C.Q≤n^5
  dCap : k*C.Q+C.Q≤n^5
  vCap : k*C.W≤n^5
  yCap : g*C.W≤n^5
  bits : Packed.width n*ell n≤n^5
  raw : 12*n*Packed.width n≤n^5
  bins : 2*n*C.W*Packed.base n≤n^6
  le : Packed.base n≤n^12
  num : 12*n≤n^5

def cost (C : Config) (n q k g : ℕ) :=
  1000+(q+g)*(100*(Packed.width n+1))+
    (q*k+g)*((100*C.K*C.K+1000)*(C.d+1)*C.wide+100*(C.W+1))

end Config
end XYSort.RAM.Restore
end

-- Solutions.RestoreSetup
section
namespace XYSort.RAM.Restore
open FP MS PJ
variable {n K Q q k g : ℕ} {s z : Data}
def cfg (K n Q : ℕ) : Config := ⟨K,Fast.depth K ((rootCeil n 10)^6),Q⟩

def measureOps (K : ℕ) : List Prim :=
  [.bin 2 .mul 5 5,.bin 2 .mul 2 5,.bin 2 .mul 2 2,.const 3 K]

def measure (K : ℕ) := Cmd.seq GB.tenth (.seq (straight (measureOps K)) GB.logLoop)

def setupOps : List Prim :=
  [.bin 165 .add 6 9,.bin 166 .add 5 9,.bin 167 .add 7 9,
   .bin 80 .add 6 9,.bin 81 .add 161 9,.bin 82 .add 162 9,
   .bin 2 .mul 0 0,.bin 3 .mul 2 0,.bin 4 .mul 2 3,.bin 3 .mul 3 3,.bin 169 .mul 3 3,
   .const 164 300,.bin 164 .mul 164 4,.bin 2 .mul 161 163,.bin 164 .add 164 2,
   .bin 170 .shl 1 168,.const 171 120000000,.bin 171 .mul 171 0]

def setup (K : ℕ) := Cmd.seq (measure K) (straight setupOps)

end XYSort.RAM.Restore
end

-- Solutions.RestoreProduct
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g a b i N : ℕ} {C : Config} {s z : Data} {x y : ℤ}
def mulArgs : List Prim :=
  [.bin 30 .add 113 9,.bin 35 .add 166 9,.bin 36 .add 114 9,.bin 39 .add 112 9,
   .bin 45 .add 65 9,.bin 46 .add 111 9]

noncomputable def scalar (K : ℕ) := Cmd.seq (Ratio.copy 64 163 9 112 165)
  (.seq (straight mulArgs) (FM.multiply K))

end XYSort.RAM.Restore
end

-- Solutions.RestoreTerm
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g a b l r j i m : ℕ} {C : Config} {s z : Data} {x y u : ℤ}
def addArgs : List Prim := [.bin 22 .add 111 9,.bin 23 .add 66 9]

def getArgs : List Prim := [.bin 67 .sub 78 1,.bin 64 .mul 67 163,.bin 64 .add 75 64,
  .bin 65 .mul 67 165,.bin 65 .add 76 65,.bin 66 .add 77 67,.load 66 66]

noncomputable def term (K : ℕ) := Cmd.seq (straight getArgs) (.seq (scalar K)
  (.seq (straight addArgs) scatter))

end XYSort.RAM.Restore
end

-- Solutions.RestoreSum
section
namespace XYSort.RAM.Restore
open MS FP PJ Finset
variable {n q k g a b l d m i : ℕ} {C : Config} {s z : Data}
noncomputable def sumLoop (K : ℕ) := rangeLoop 78 81 1 (term K)

end XYSort.RAM.Restore
end

-- Solutions.RestoreRow
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g a b l d m i : ℕ} {C : Config} {s z : Data}
def rowArgs : List Prim :=
  [.bin 69 .sub 89 1,.bin 51 .add 171 9,
   .bin 70 .add 110 9,.bin 71 .mul 69 171,.bin 71 .add 88 71,
   .bin 72 .add 171 9,.bin 73 .add 170 9,.bin 74 .add 169 9,
   .bin 75 .mul 69 83,.bin 75 .add 82 75,
   .bin 76 .mul 69 85,.bin 76 .add 84 76,
   .bin 77 .mul 69 87,.bin 77 .add 86 77,.const 78 1]

noncomputable def row (K : ℕ) := Cmd.seq (straight rowArgs)
  (.seq (DV.wipe 70) (.seq (sumLoop K) Packed.normalize))

end XYSort.RAM.Restore
end

-- Solutions.RestoreBlock
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g m t i w : ℕ} {C : Config} {s z : Data}
noncomputable def block (K : ℕ) := rangeLoop 89 80 1 (row K)

end XYSort.RAM.Restore
end

-- Solutions.RestoreArgs
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g : ℕ} {C : Config}
def prepare : List Prim :=
  [.bin 100 .mul 0 0,.bin 100 .mul 100 100,.bin 100 .mul 100 0,
   .const 110 340,.bin 110 .mul 110 100,.const 111 341,
   .bin 111 .mul 111 100,.const 112 342,.bin 112 .mul 112 100,
   .const 113 343,.bin 113 .mul 113 100,.const 114 344,
   .bin 114 .mul 114 100]

def source : List Prim :=
  [.bin 80 .add 160 9,.bin 81 .add 161 9,.const 82 312,
   .bin 82 .mul 82 100,.bin 83 .mul 161 163,.const 84 330,
   .bin 84 .mul 84 100,.const 85 0,.const 86 332,
   .bin 86 .mul 86 100,.const 87 0,.const 88 320,
   .bin 88 .mul 88 100,.const 89 1]

def gather : List Prim :=
  [.bin 80 .add 162 9,.const 81 1,.bin 82 .add 164 9,
   .const 83 0,.const 84 331,.bin 84 .mul 84 100,
   .bin 85 .add 165 9,.const 86 333,.bin 86 .mul 86 100,
   .const 87 1,.const 88 321,.bin 88 .mul 88 100,
   .const 89 1]

end XYSort.RAM.Restore
end

-- Solutions.RestoreRun
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g : ℕ}
noncomputable def run (K : ℕ) := Cmd.seq (straight prepare)
  (.seq (straight source) (.seq (block K) (.seq (straight gather) (block K))))

end XYSort.RAM.Restore
end

-- Solutions.PackedSetup
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap
variable {n q g r k i j : ℕ} {s z : Data}
def headOps : List Prim :=
  [.bin 2 .mul 0 0,.bin 72 .mul 2 2,.bin 2 .mul 72 0,.bin 60 .mul 72 65,
   .const 3 320,.bin 70 .mul 3 2,.bin 71 .add 70 2,.bin 62 .add 71 2,
   .bin 63 .add 62 2,.bin 64 .add 63 2,.bin 61 .add 160 162]

def tailOps : List Prim :=
  [.const 3 120000000,.bin 69 .mul 3 0,.const 3 2,.bin 68 .sub 69 3,
   .bin 73 .add 0 0,.bin 74 .add 73 0,.bin 3 .mul 69 74,.bin 77 .add 72 3,
   .const 3 18,.bin 78 .mul 3 0,.bin 79 .add 72 74]

def setup := Cmd.seq (.bin 73 .add 170 9) (.seq (straight biasOps)
  (.seq (straight headOps) (straight tailOps)))

end XYSort.RAM.Packed
end

-- Solutions.PackedTie
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap
variable {n q g k i j : ℕ} {s z : Data}
def tieOp := Cmd.ifLE 18 0 (straight [.bin 2 .sub 18 1,.bin 3 .mul 2 0])
  (straight [.bin 2 .sub 18 1,.bin 3 .sub 18 0])

def tieSave : List Prim :=
  [.bin 4 .rem 3 170,.bin 5 .div 3 170,.bin 6 .add 72 2,.store 6 4,
   .bin 6 .add 79 2,.store 6 5,.bin 6 .add 64 2,.store 6 65]

def first := loopOver 73 (.seq tieOp (straight tieSave))

def last := loopOver 78 (straight [.bin 2 .sub 18 1,.bin 2 .add 77 2,.store 2 9])

def prepare := Cmd.seq last first

end XYSort.RAM.Packed
end

-- Solutions.PackedSave
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap
variable {n q g k i j : ℕ} {s z : Data} {x f : Fin (q+g) → ℤ}
def putOps : List Prim :=
  [.bin 2 .sub 18 1,.bin 3 .add 63 2,.load 3 3,.bin 4 .add 64 2,.load 5 4,
   .bin 3 .add 3 5,.bin 3 .add 3 66,.bin 3 .rem 3 60,.bin 5 .div 3 170,.store 4 5,
   .bin 3 .rem 3 170,.bin 6 .div 67 68,.bin 3 .add 3 6,.bin 3 .rem 3 170,
   .bin 6 .add 67 1,.bin 6 .mul 6 74,.bin 6 .add 72 6,.bin 6 .add 6 2,.store 6 3]

def saveRound := loopOver 73 (straight putOps)

end XYSort.RAM.Packed
end

-- Solutions.PackedVector
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap
variable {n q g k i j : ℕ} {s z : Data} {x : Fin (q+g) → ℤ}
def chooseAddr := Cmd.ifLE 18 160 (straight [.bin 2 .sub 18 1,.bin 3 .mul 2 69,.bin 3 .add 70 3])
  (straight [.bin 2 .sub 18 1,.bin 3 .sub 2 160,.bin 3 .mul 3 69,.bin 3 .add 71 3])

def loadDigit : List Prim :=
  [.bin 4 .sub 67 1,.bin 3 .add 3 4,.load 3 3,.bin 2 .add 62 2,.store 2 3]

def getVector := loopOver 61 (.seq chooseAddr (straight loadDigit))

end XYSort.RAM.Packed
end

-- Solutions.PackedPass
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap Gap Signed
variable {n q g k M : ℕ} {s z : Data} {x : Fin (q+g) → ℤ}
  {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {G : Vertex n → Fin (q+g) → ℤ}
def roundCmd := Cmd.seq getVector (.seq Dual.forwardCode saveRound)

def passes := rangeLoop 67 68 1 roundCmd

end XYSort.RAM.Packed
end

-- Solutions.PackedFinish
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap Gap Signed Endpt Finset
variable {n q g k M : ℕ} {s z : Data} {u : Fin q → ℤ} {d : Fin g → ℤ}
  {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {G : Vertex n → Fin (q+g) → ℤ}
def finishOps : List Prim := [.bin 50 .mul 0 0,.bin 50 .mul 50 0,.bin 43 .add 72 9]

def restore := Cmd.seq setup (.seq prepare (.seq passes (straight finishOps)))

end XYSort.RAM.Packed
end

-- Solutions.RestoreFinish
section
namespace XYSort.RAM.Restore
open MS Endpt Request Gap Gap.OpMap Cross Signed Blocks PCols Finset Cut.Columns
open scoped Classical
noncomputable section
variable {n M K l : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
  {F good : Finset (Fin M)} {A : Plan M F} {C : Config}
  {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
  {e : Order A n}
  {x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ}
  {w : Fin l → ℕ}
def finish (H : ℕ) := Cmd.seq (run H) Packed.restore

end
end XYSort.RAM.Restore
end

-- Solutions.LocalLookup
section
namespace XYSort.RAM.Restore.Local
open Blocks MS Finset Cut Cut.Columns FP
open scoped Classical
variable {n W p k f j r b t : ℕ} {s z : Data} {v : ℤ}
def rounds (pivotMode : Bool) := if pivotMode then 1 else digitRounds

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalProbe
section
namespace XYSort.RAM.Restore.Local
open MS FP
variable {n W f k j r b d t a Q : ℕ} {s z : Data} {v : ℤ} {mode : Bool}
def keyOps (mode : Bool) : List Prim :=
  if mode then [.bin 43 .add 61 1,.bin 43 .add 62 43]
  else [.bin 3 .add 68 1,.bin 43 .add 61 3,.load 43 43,.bin 43 .add 43 3,.bin 43 .add 62 43]

def fetchOps : List Prim :=
  [.bin 3 .sub 60 1,.bin 35 .add 64 3,.load 35 35,.bin 39 .add 63 3,.load 39 39,
    .load 4 43,.bin 4 .sub 4 1,.bin 4 .mul 4 35,.bin 39 .add 39 4]

def addOps : List Prim := [.bin 35 .add 80 9,.bin 39 .add 66 9,.bin 45 .add 65 9,.bin 46 .add 66 9]

def sumCmd := Cmd.seq (straight addOps) (arith false)

def visit (mode : Bool) := Cmd.seq (straight (keyOps mode))
  (.seq (straight fetchOps) (.seq extend sumCmd))

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalHead
section
namespace XYSort.RAM.Restore.Local
open MS FP
variable {n W f k j r b d t a Q : ℕ} {s z : Data} {v : ℤ} {mode : Bool}
def indexOps (mode : Bool) : List Prim := [
  .bin 20 .mul 0 0,.bin 20 .mul 20 20,.bin 20 .mul 20 0,.bin 3 .sub 69 1,
  .bin 4 .mul 3 80,.const 66 (if mode then 330 else 331),.bin 66 .mul 66 20,
  .bin 66 .add 66 4,.const 67 (rounds mode)] ++
  if mode then [
    .const 4 29,.bin 4 .mul 4 20,.bin 4 .add 4 3,.load 4 4,
    .const 21 217,.bin 21 .mul 21 20,.bin 21 .add 21 4,.load 21 21,.bin 21 .sub 21 1,
    .const 22 223,.bin 22 .mul 22 20,.bin 22 .add 22 4,.load 22 22]
  else [.bin 21 .add 3 9,.const 22 220,.bin 22 .mul 22 20,.bin 22 .add 22 3,.load 22 22]

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalBegin
section
namespace XYSort.RAM.Restore.Local
open MS FP Finset
variable {n W f k j r b d t a Q : ℕ} {s z : Data} {v : ℤ} {mode : Bool}
def headOps : List Prim :=
  [.const 60 243,.bin 60 .mul 60 20,.bin 60 .add 60 22,.load 60 60,
   .const 4 328,.bin 4 .mul 4 20,.bin 60 .add 4 60,.load 60 60,
   .const 61 219,.bin 61 .mul 61 20,.bin 61 .add 61 21,.load 61 61,
   .const 62 30,.bin 62 .mul 62 20,.const 63 325,.bin 63 .mul 63 20,
   .const 64 326,.bin 64 .mul 64 20,.const 65 329,.bin 65 .mul 65 20]

def beginOps (mode : Bool) := Cmd.seq (straight (indexOps mode)) (straight headOps)

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalOne
section
namespace XYSort.RAM.Restore.Local
open MS FP Finset
variable {n W f k j r b d t a Q : ℕ} {s z : Data} {v : ℤ} {mode : Bool}
def collect (mode : Bool) :=
  Cmd.ifLE 1 60 (GCols.loop 68 67 (visit mode)) .skip

def single (mode : Bool) :=
  Cmd.seq (beginOps mode) (.seq clear (collect mode))

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalScan
section
namespace XYSort.RAM.Restore.Local
open MS FP Finset
variable {n W m : ℕ} {s z : Data}
def scan (mode : Bool) := GCols.loop 69 (if mode then 81 else 82) (single mode)

def command := Cmd.seq (scan true) (scan false)

end XYSort.RAM.Restore.Local
end

-- Solutions.RestoreReady
section
namespace XYSort.RAM.Restore
set_option exponentiation.threshold 1100
open MS Endpt Request Gap Gap.OpMap Cross Signed Blocks PCols Finset Cut.Columns Filter
open scoped Classical
noncomputable section
variable {n M K l q k d g H B : ℕ} {s z a : Data} {U : Program} {P Q : Fin M → IndexPair n}
structure Large (H n : ℕ) : Prop where
  big : 120000000≤n
  all : ∀ U : Program, 70≤U.factor → Fast.factor H≤U.factor+1 →
      ∀ q k g B : ℕ, q≤sourceLimit n → k≤q → g≤12*n → 0<B → B≤n^3 →
      (cfg H n B).Room n q k g (radix U n) ∧ (cfg H n B).W≤n ∧
      (cfg H n B).cost n q k g≤200000000000*n^2
  prec : ∀ q B : ℕ, q≤sourceLimit n → ∀ w : ℕ, (w:ℝ)≤(n:ℝ)^(53/100:ℝ) →
        ratioHeight n q+w+20 ≤ (cfg H n B).W

end
end XYSort.RAM.Restore
end

-- Solutions.RestoreAssemble
section
namespace XYSort.RAM.Restore
open MS Endpt Request Gap Gap.OpMap Cross Signed Blocks PCols Finset Cut.Columns
open scoped Classical
noncomputable section
variable {n M K l r H B : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
  {F good : Finset (Fin M)} {A : Plan M F}
  {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
  {e : Order A n}
  {x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ}
  {w : Fin l → ℕ}
local notation "q₀" => (Finset.card (sources D T))
local notation "g₀" => matrixRows tag P Q D T hp
local notation "c₀" => compactGaps P Q (transforms tag P Q D T hp) F
local notation "H₀" => physical n A c₀ R e
local notation "C₀" => (cfg H n B)
def assemble (H : ℕ) (core : Cmd) := Cmd.seq (setup H) (.seq core (finish H))

end
end XYSort.RAM.Restore
end

-- Solutions.LocalShiftLoop
section
namespace XYSort.RAM.Restore.Local.Step
open MS Finset
variable {n W Q k m a : ℕ} {s z : Data}
def fold (k : ℕ) (body : Cmd) := GCols.loop 68 k body

end XYSort.RAM.Restore.Local.Step
end

-- Solutions.LocalShiftSteps
section
namespace XYSort.RAM.Restore.Local.Step
open MS Finset
variable {n W Q k m a b d w i v : ℕ} {s z : Data}
def widths : List Prim :=
  [.bin 3 .sub 68 1,.bin 4 .add 62 3,.load 4 4,.const 3 12,.bin 65 .add 65 3]

def addWidth : List Prim :=
  [.bin 4 .sub 4 1,.bin 4 .add 61 4,.load 4 4,.bin 65 .add 65 4]

def widthCmd := Cmd.seq (straight widths) (.ifLE 1 4 (straight addWidth) .skip)

def load : List Prim :=
  [.bin 2 .sub 68 1,.bin 3 .add 63 2,.load 3 3,.bin 4 .add 64 2,.load 4 4]

def first := Cmd.ifLE 60 3 .skip (.bin 65 .add 65 4)

def second := Cmd.ifLE 1 3 (.ifLE 3 60 (.bin 65 .add 65 4) .skip) .skip

def chargeCmd := Cmd.seq first second

def weightCmd := Cmd.seq (straight load) chargeCmd

end XYSort.RAM.Restore.Local.Step
end

-- Solutions.LocalShiftBoth
section
namespace XYSort.RAM.Restore.Local.Step
open MS Blocks Finset
variable {n W b N d : ℕ} {s z : Data} {C : Finset ℕ} {r w : ℕ → ℕ}
def both := Cmd.seq (fold 60 widthCmd) (fold 172 weightCmd)

def write := Cmd.seq both (.store 66 65)

end XYSort.RAM.Restore.Local.Step
end

-- Solutions.LocalShiftHead
section
namespace XYSort.RAM.Restore.Local.Step
open MS Blocks Finset
variable {n W j a N u : ℕ} {s z : Data} {C : Finset ℕ} {r w : ℕ → ℕ} {mode : Bool}
def prepare (mode : Bool) : List Prim := [
  .const 61 326,.bin 61 .mul 61 20,.const 62 328,.bin 62 .mul 62 20,
  .const 63 243,.bin 63 .mul 63 20,.const 64 230,.bin 64 .mul 64 20,
  .bin 60 .add 63 22,.load 60 60,.const 65 100,.bin 65 .mul 65 168,.bin 65 .mul 60 65,
  .const 66 (if mode then 332 else 333),.bin 66 .mul 66 20,.bin 4 .sub 69 1,.bin 66 .add 66 4]

def one (mode : Bool) := Cmd.seq (straight (indexOps mode)) (.seq (straight (prepare mode)) write)

end XYSort.RAM.Restore.Local.Step
end

-- Solutions.LocalShiftScan
section
namespace XYSort.RAM.Restore.Local.Step
open MS Blocks Finset
variable {n W j a N m Q u : ℕ} {s z : Data} {C : Finset ℕ} {r w : ℕ → ℕ} {mode : Bool}
def scan (mode : Bool) := GCols.loop 69 (if mode then 81 else 82) (one mode)

def command := Cmd.seq (scan true) (scan false)

end XYSort.RAM.Restore.Local.Step
end

-- Solutions.LocalExecute
section
namespace XYSort.RAM.Restore.Local
open MS FP Blocks Finset Cut.Columns
open scoped Classical
variable {n W r q : ℕ} {s : Data}
variable {M l : ℕ} {G J good : Finset (Fin M)} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes G) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {u : J → ℕ}
    {R : RowPartition ((Bins.plan L α u rep r).kept n (Hpar n) good)
      ((Bins.plan L α u rep r).block (Hpar n)) l}
    {e : Order (Bins.plan L α u rep r) n}
    {x : ∀ i : Fin l, Fin ((Bins.plan L α u rep r).cols (Hpar n) digitRounds (R.id i)).card → ℤ}
    {w : Fin l → ℕ}
local notation "B" => (Bins.plan L α u rep r)
local notation "D" => (GCols.guide n L e)
variable {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ} {rank : J → ℕ}
def full := Cmd.seq command Step.command

end XYSort.RAM.Restore.Local
end

-- Solutions.RestoreComplete
section
namespace XYSort.RAM.Restore
open MS Endpt Request Gap Gap.OpMap Cross Signed Blocks PCols Finset Cut.Columns
open scoped Classical
noncomputable section
variable {n M K l r H B : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
  {F good J : Finset (Fin M)} {δ : Fin M → ℝ} {L : Bins.Layout (Bins.enumTimes F) δ}
  {α : Fin M → Fin M → ℚ} {u : J → ℕ}
  {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
  {R : RowPartition ((Bins.plan L α u rep r).kept n (Hpar n) good)
      ((Bins.plan L α u rep r).block (Hpar n)) l}
  {e : Order (Bins.plan L α u rep r) n}
  {x : ∀ i : Fin l, Fin ((Bins.plan L α u rep r).cols (Hpar n) digitRounds (R.id i)).card → ℤ}
  {w : Fin l → ℕ} {rank : J → ℕ}
local notation "q₀" => (Finset.card (sources D T))
local notation "g₀" => matrixRows tag P Q D T hp
local notation "c₀" => compactGaps P Q (transforms tag P Q D T hp) F
local notation "A₀" => (Bins.plan L α u rep r)
local notation "H₀" => physical n A₀ c₀ R e
local notation "C₀" => (cfg H n B)
def complete (H : ℕ) := assemble H Local.full

end
end XYSort.RAM.Restore
end


