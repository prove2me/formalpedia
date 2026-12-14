-- Prove2me | Definitions.hex_8a.hex_40.Def_CongruencyTU_M03RowRam
-- name    : CongruencyTU_M03RowRam
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-12-14T21:16:00.903371+00:00
-- url     : https://prove2.me/theorems/8a40443d-8abf-5e38-b214-911eeb0d3529
-- title:
--   Layer 3 RowSolver RAM program, strided multi-call interpreter, and layout definitions
-- statement:
--   Defines the strided multi-call RAM interpreter CallS, array/matrix memory layout predicates, reusable vector RAM kernels, Layer 3 complexity polynomials, and the complete RowSolver host RAM program rowHostStmt.
-- source:
--   Auxiliary definitions for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The definitions and formalization are original to this work.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_9f.hex_46.Def_CongruencyTU_RamToolkit
import Definitions.hex_a9.hex_64.Def_CongruencyTU_M03Machine
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath
import Definitions.hex_e5.hex_1a.Def_CongruencyTU_M03ValueSpec

/-! RAM interpreter, layout, vector-kernel, and Layer 3 RowSolver host program definitions
for the reduction `BoundedValueSpec → RowSolver`. -/

section

open Matrix CongruencyTU CongruencyTU.M03 Polynomial
set_option autoImplicit false
namespace CongruencyTU.M03.RowTraceBounds
/-- Fixed polynomial bounding `|J_d| + bitSize (encVec h_d)` as a function of `|J|` ONLY. -/
noncomputable def dualParamPoly : Polynomial ℕ :=
  C 20 * X ^ 3 + C 50 * X ^ 2 + C 50 * X + C 20

/-- Fixed polynomial bounding `bitSize J_d` as a function of `bitSize J`. -/
noncomputable def dualBitPoly : Polynomial ℕ :=
  C 60 * X ^ 3 + C 120 * X ^ 2 + C 120 * X + C 60

end CongruencyTU.M03.RowTraceBounds
end
section
open CongruencyTU
set_option autoImplicit false
namespace CongruencyTURam
namespace CallS
/-- `R[dst] := R[base + stride * x]`. -/
def ld (w x dst : ℕ) : Stmt :=
  .seq (.op (.const (w + 4) (x : ℤ)))
    (.seq (.op (.mul (w + 4) (w + 4) (w + 7)))
      (.seq (.op (.add (w + 4) (w + 4) w)) (.op (.load dst (w + 4)))))

/-- `R[base + stride * x] := R[src]`. -/
def st (w x src : ℕ) : Stmt :=
  .seq (.op (.const (w + 4) (x : ℤ)))
    (.seq (.op (.mul (w + 4) (w + 4) (w + 7)))
      (.seq (.op (.add (w + 4) (w + 4) w)) (.op (.store (w + 4) src))))

/-- `R[w+4] := base + stride * max(R[x], 0)`. -/
def toAddr (w x : ℕ) : Stmt :=
  .seq (.op (.const (w + 6) 0)) (.ite x (w + 6) (.op (.copy (w + 4) w))
    (.seq (.op (.mul (w + 4) x (w + 7))) (.op (.add (w + 4) (w + 4) w))))

def next (w i : ℕ) : Stmt := .op (.const (w + 1) ((i : ℤ) + 1))

def finish (w i d : ℕ) : Stmt := .seq (st w d (w + 3)) (next w i)

def arith (w i : ℕ) (mk : ℕ → ℕ → ℕ → Instr) (d a b : ℕ) : Stmt :=
  .seq (.seq (ld w a (w + 3)) (.seq (ld w b (w + 5)) (.op (mk (w + 3) (w + 3) (w + 5)))))
    (finish w i d)

/-- The host code for instruction `ins` at address `i` of a program of length `n`. -/
def body (w n i : ℕ) : Instr → Stmt
  | .const d v => .seq (.op (.const (w + 3) v)) (finish w i d)
  | .copy d a => .seq (ld w a (w + 3)) (finish w i d)
  | .add d a b => arith w i .add d a b
  | .sub d a b => arith w i .sub d a b
  | .mul d a b => arith w i .mul d a b
  | .div d a b => arith w i .div d a b
  | .mod d a b => arith w i .mod d a b
  | .jle a b t => .seq (ld w a (w + 3)) (.seq (ld w b (w + 5))
      (.ite (w + 3) (w + 5) (.op (.const (w + 1) t)) (next w i)))
  | .load d a => .seq (.seq (ld w a (w + 3)) (.seq (toAddr w (w + 3))
      (.op (.load (w + 3) (w + 4))))) (finish w i d)
  | .store a v => .seq (ld w v (w + 3)) (.seq (ld w a (w + 5))
      (.seq (toAddr w (w + 5)) (.seq (.op (.store (w + 4) (w + 3))) (next w i))))
  | .coin d => .seq (.op (.const (w + 3) 0)) (finish w i d)
  | .query a => .seq (.op (.const (w + 3) 0)) (finish w i a)
  | .halt => .op (.const (w + 1) n)

/-- Dispatch on the simulated program counter `R[w+1]`. -/
def dispatch (w n : ℕ) : ℕ → List Instr → Stmt
  | _, [] => skip (w + 6)
  | i, ins :: rest => .seq (.op (.const (w + 6) i))
      (.ite (w + 1) (w + 6) (body w n i ins) (dispatch w n (i + 1) rest))

/-- Run `P` on the simulated registers at `base = R[w]`, `stride = R[w+7]`. -/
def sim (w : ℕ) (P : Program) : Stmt :=
  .seq (.op (.const (w + 1) 0)) (.seq (.op (.const (w + 2) ((P.length : ℤ) - 1)))
    (.loop (w + 1) (w + 2) (dispatch w P.length 0 P)))

/-- The simulated register file `g` sits at `base + stride * j`. -/
def Match (stride base : ℕ) (r g : ℕ → ℤ) : Prop := ∀ j, r (base + stride * j) = g j

/-- Host register `y` belongs to the strided region `(stride, base)`. -/
def InReg (stride base y : ℕ) : Prop := ∃ j, y = base + stride * j

/-- Host registers outside the region, other than `w+1, …, w+6`, keep their values. -/
def Keep (w stride base : ℕ) (r r' : ℕ → ℤ) : Prop :=
  ∀ y, ¬ InReg stride base y → (y ≤ w ∨ w + 7 ≤ y) → r' y = r y

/-- Outside the region only `w+1` and `w+3, …, w+6` may change. -/
def Frm (w stride base : ℕ) (r r' : ℕ → ℤ) : Prop :=
  ∀ y, ¬ InReg stride base y → y ≠ w + 1 → y ≠ w + 3 → y ≠ w + 4 → y ≠ w + 5 → y ≠ w + 6 →
    r' y = r y

variable {B : ℤ}
end CallS
end CongruencyTURam
end
section

open Matrix CongruencyTU CongruencyTU.M03
set_option autoImplicit false
namespace CongruencyTURam.M03Layout
/-- Vector `v` stored at `base + stride * i`. -/
def ArrayAt (r : ℕ → ℤ) (base stride : ℕ) {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, r (base + stride * i.val) = v i

/-- Row-major matrix `A` stored at `base + stride * (i * n + j)`. -/
def MatAt (r : ℕ → ℤ) (base stride : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), r (base + stride * (i.val * n + j.val)) = A i j

/-- List `l` stored at `base + stride * i`. -/
def ListAt (r : ℕ → ℤ) (base stride : ℕ) (l : List ℤ) : Prop :=
  ∀ (i : ℕ) (hi : i < l.length), r (base + stride * i) = l[i]

/-- All registers `≥ lim` are zero. -/
def ZeroAbove (r : ℕ → ℤ) (lim : ℕ) : Prop :=
  ∀ y, lim ≤ y → r y = 0

end CongruencyTURam.M03Layout
end
section

open CongruencyTU CongruencyTURam.M03Layout
set_option autoImplicit false
namespace CongruencyTURam.M03Emit
variable {B : ℤ}
def emitLoopBody : Stmt :=
  Stmt.seqs
    [ .op (.add 4 1 2),
      .op (.load 6 4),
      .op (.const 4 2),
      .op (.add 4 4 2),
      .op (.store 4 6),
      .op (.add 2 2 5) ]

def loadRegStmt (reg off : ℕ) : Stmt :=
  .seq (.op (.const reg (off : ℤ))) (.seq (.op (.add reg reg 1)) (.op (.load reg reg)))

def emitTail : Stmt :=
  Stmt.seqs
    [ loadRegStmt 7 5,
      loadRegStmt 6 4,
      loadRegStmt 5 3,
      loadRegStmt 4 2,
      loadRegStmt 3 1,
      .op (.load 2 1),
      .op (.const 1 2) ]

def emitTwoVecStmt (rLen rBase : ℕ) : Stmt :=
  Stmt.seqs
    [ .op (.add 0 rLen 5),
      .op (.copy 1 rBase),
      .op (.const 2 6),
      .op (.sub 3 rLen 5),
      .loop 2 3 emitLoopBody,
      emitTail ]

end CongruencyTURam.M03Emit
end
section

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTURam.M03Layout
set_option autoImplicit false
namespace CongruencyTURam.M03VecOps
variable {B : ℤ}
def absStmt (x out : ℕ) : Stmt :=
  .ite x 6 (.op (.sub out 6 x)) (.op (.copy out x))

def maxAbsBody (rBase rCtr rAddr rVal rAbs rMax : ℕ) : Stmt :=
  Stmt.seqs
    [ .op (.add rAddr rBase rCtr),
      .op (.load rVal rAddr),
      absStmt rVal rAbs,
      .ite rMax rAbs (.op (.copy rMax rAbs)) (skip rMax) ]

def maxAbsStmt (rBase rLen rCtr rLim rAddr rVal rAbs rMax : ℕ) : Stmt :=
  Stmt.seqs
    [ .op (.const rMax 0),
      .op (.sub rLim rLen 5),
      forUp rCtr rLim (maxAbsBody rBase rCtr rAddr rVal rAbs rMax) ]

def sumVecBody (rBase rCtr rAddr rVal rAcc : ℕ) : Stmt :=
  Stmt.seqs
    [ .op (.add rAddr rBase rCtr),
      .op (.load rVal rAddr),
      .op (.add rAcc rAcc rVal) ]

def sumVecStmt (rBase rLen rCtr rLim rAddr rVal rAcc : ℕ) : Stmt :=
  Stmt.seqs
    [ .op (.const rAcc 0),
      .op (.sub rLim rLen 5),
      forUp rCtr rLim (sumVecBody rBase rCtr rAddr rVal rAcc) ]

def pow2Stmt (rLen rCtr rLim rPow : ℕ) : Stmt :=
  Stmt.seqs
    [ .op (.const rPow 1),
      .op (.sub rLim rLen 5),
      forUp rCtr rLim (.op (.add rPow rPow rPow)) ]

def rowPerturbBody (rC rA rCtr rPowN rPowJ rAddr rVal : ℕ) : Stmt :=
  Stmt.seqs
    [ .op (.add rAddr rC rCtr),
      .op (.load rVal rAddr),
      .op (.mul rVal rPowN rVal),
      .op (.add rVal rVal rPowJ),
      .op (.add rVal rVal rVal),
      .op (.add rAddr rA rCtr),
      .op (.store rAddr rVal),
      .op (.add rPowJ rPowJ rPowJ) ]

def rowPerturbStmt (rC rA rLen rCtr rLim rPowN rPowJ rAddr rVal : ℕ) : Stmt :=
  Stmt.seqs
    [ pow2Stmt rLen rCtr rLim rPowN,
      .op (.const rPowJ 1),
      .op (.sub rLim rLen 5),
      forUp rCtr rLim (rowPerturbBody rC rA rCtr rPowN rPowJ rAddr rVal) ]

def copyInputBody (rPos rDst rCtr rAddr rVal : ℕ) : Stmt :=
  Stmt.seqs
    [ .op (.add rAddr rPos rCtr),
      readStmt 2 3 1 rAddr rVal,
      .op (.add rAddr rDst rCtr),
      .op (.store rAddr rVal) ]

def copyInputStmt (rPos rDst rLen rCtr rLim rAddr rVal : ℕ) : Stmt :=
  Stmt.seqs
    [ .op (.sub rLim rLen 5),
      forUp rCtr rLim (copyInputBody rPos rDst rCtr rAddr rVal) ]

end CongruencyTURam.M03VecOps
end
section

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTURam.M03Layout CongruencyTURam.M03VecOps
set_option autoImplicit false
namespace CongruencyTURam.M03Row
/-- Exact host memory layout for Layer 3 (`RowSolver`) on dimensions `(k, n)`. -/
structure RowLay (k n : ℕ) where
  D : ℕ
  hD : D = 64 * (2 + k * n + k + n)

namespace RowLay
variable {k n : ℕ}
abbrev L (_ : RowLay k n) : ℕ := 2 + k * n + k + n
abbrev rp (_ : RowLay k n) : ℕ := k + n
abbrev Np (_ : RowLay k n) : ℕ := n + (k + n)
abbrev rd (_ : RowLay k n) : ℕ := (n + (k + n)) + (k + n)
abbrev Nd (_ : RowLay k n) : ℕ := (k + n) + ((n + (k + n)) + (k + n))
def lenJd (Y : RowLay k n) : ℕ := 2 + Y.rd * Y.Nd + Y.rd + Y.Nd
def baseT (Y : RowLay k n) : ℕ := 64 * Y.D
def baseB (Y : RowLay k n) : ℕ := Y.baseT + k * n
def baseC (Y : RowLay k n) : ℕ := Y.baseB + k
def baseU (Y : RowLay k n) : ℕ := Y.baseC + n
def baseAp (Y : RowLay k n) : ℕ := Y.baseU + n
def baseHp (Y : RowLay k n) : ℕ := Y.baseAp + Y.rp * Y.Np
def baseCS (Y : RowLay k n) : ℕ := Y.baseHp + Y.rp
def baseX (Y : RowLay k n) : ℕ := Y.baseCS + Y.Np
def base0 (Y : RowLay k n) : ℕ := Y.baseX + n
def stride (_ : RowLay k n) : ℕ := n + 1

end RowLay
/-- Persistent header registers `2, 3, 5, 6, 7, 10..17, 22..30, 47` match `Y`. -/
def RowConsts {k n : ℕ} (Y : RowLay k n) (r : ℕ → ℤ) : Prop :=
  r 2 = Y.D ∧ r 3 = 63 ∧ r 5 = 1 ∧ r 6 = 0 ∧ r 7 = 2 ∧
  r 10 = k ∧ r 11 = n ∧ r 12 = (k * n : ℕ) ∧
  r 13 = Y.rp ∧ r 14 = Y.Np ∧ r 15 = Y.rd ∧ r 16 = Y.Nd ∧ r 17 = Y.lenJd ∧
  r 22 = Y.baseT ∧ r 23 = Y.baseB ∧ r 24 = Y.baseC ∧ r 25 = Y.baseU ∧
  r 26 = Y.baseAp ∧ r 27 = Y.baseHp ∧ r 28 = Y.baseCS ∧ r 29 = Y.baseX ∧
  r 30 = Y.base0 ∧ r 47 = Y.stride

/-- `for i = 0..M-1 { for j = 0..N-1 { body } }` using counters `50, 52` and limits `51, 53`. -/
def for2D (rM rN : ℕ) (body : Stmt) : Stmt :=
  Stmt.seqs
    [ .op (.sub 51 rM 5),
      .op (.sub 53 rN 5),
      forUp 50 51 (forUp 52 53 body) ]

/-- Clean cell body for `boxA T i j` (`i = R[50]`, `j = R[52]`):
writes `R[baseAp + i * Np + j] := boxA T i j` using scratch `54..60`. -/
def buildApBody : Stmt :=
  Stmt.seqs
    [ .op (.sub 59 11 5), -- R[59] = n - 1
      .ite 52 59
        (Stmt.seqs
          [ .op (.sub 60 10 5), -- R[60] = k - 1
            .ite 50 60
              (Stmt.seqs -- j < n ∧ i < k: load T[i, j]
                [ .op (.mul 54 50 11),
                  .op (.add 54 54 52),
                  .op (.add 54 54 22),
                  .op (.load 56 54) ])
              (Stmt.seqs -- j < n ∧ i ≥ k: 1 if i - k = j else 0
                [ .op (.sub 57 50 10),
                  .ite 57 52
                    (.ite 52 57 (.op (.const 56 1)) (.op (.const 56 0)))
                    (.op (.const 56 0)) ]) ])
        (Stmt.seqs -- j ≥ n: 1 if j - n = i else 0
          [ .op (.sub 57 52 11),
            .ite 57 50
              (.ite 50 57 (.op (.const 56 1)) (.op (.const 56 0)))
              (.op (.const 56 0)) ]),
      .op (.mul 54 50 14),
      .op (.add 54 54 52),
      .op (.add 54 54 26),
      .op (.store 54 56) ]

def buildApStmt : Stmt := for2D 13 14 buildApBody

end CongruencyTURam.M03Row
end
section

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTURam.M03Layout CongruencyTURam.M03VecOps
set_option autoImplicit false
namespace CongruencyTURam.M03Row
def for1D (rM : ℕ) (body : Stmt) : Stmt :=
  Stmt.seqs
    [ .op (.sub 51 rM 5),
      forUp 50 51 body ]

def buildHpRowInner : Stmt :=
  Stmt.seqs
    [ .op (.add 54 59 52),
      .op (.load 56 54),
      .op (.add 58 58 56) ]

def buildHpTopBody : Stmt :=
  Stmt.seqs
    [ .op (.mul 59 50 11),
      .op (.add 59 59 22),
      .op (.const 58 0),
      .op (.sub 53 11 5),
      forUp 52 53 buildHpRowInner,
      .op (.mul 58 58 19),
      .op (.add 54 23 50),
      .op (.load 56 54),
      .op (.add 58 56 58),
      .op (.add 54 27 50),
      .op (.store 54 58) ]

def buildHpBotBody : Stmt :=
  Stmt.seqs
    [ .op (.add 58 19 19),
      .op (.add 54 27 10),
      .op (.add 54 54 50),
      .op (.store 54 58) ]

def buildHpStmt : Stmt :=
  .seq (for1D 10 buildHpTopBody) (for1D 11 buildHpBotBody)

def buildCSInner : Stmt :=
  Stmt.seqs
    [ .op (.mul 54 52 14),
      .op (.add 54 54 50),
      .op (.add 54 54 26),
      .op (.load 56 54),
      .op (.add 58 58 56) ]

def buildCSBody : Stmt :=
  Stmt.seqs
    [ .op (.const 58 0),
      .op (.sub 53 13 5),
      forUp 52 53 buildCSInner,
      .op (.add 54 28 50),
      .op (.store 54 58) ]

def buildColSumStmt : Stmt := for1D 14 buildCSBody

end CongruencyTURam.M03Row
end
section

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTURam.M03Layout CongruencyTURam.M03VecOps
set_option autoImplicit false
namespace CongruencyTURam.M03Row
def storeGuest (rIdx rVal : ℕ) : Stmt :=
  Stmt.seqs
    [ .op (.mul 61 rIdx 47),
      .op (.add 61 61 40),
      .op (.store 61 rVal) ]

def writeGuestHeaderStmt : Stmt :=
  Stmt.seqs
    [ .op (.store 40 17),
      storeGuest 5 15,
      storeGuest 7 16 ]

def writeAdBody : Stmt :=
  Stmt.seqs
    [ .op (.sub 59 13 5), -- R[59] = rp - 1
      .ite 52 59
        (Stmt.seqs
          [ .op (.sub 60 14 5), -- R[60] = Np - 1
            .ite 50 60
              (Stmt.seqs -- j < rp ∧ i < Np: load Ap[j, i] = R[baseAp + j * Np + i]
                [ .op (.mul 54 52 14),
                  .op (.add 54 54 50),
                  .op (.add 54 54 26),
                  .op (.load 56 54) ])
              (Stmt.seqs -- j < rp ∧ i ≥ Np: 1 if i - Np = j else 0
                [ .op (.sub 57 50 14),
                  .ite 57 52
                    (.ite 52 57 (.op (.const 56 1)) (.op (.const 56 0)))
                    (.op (.const 56 0)) ]) ])
        (Stmt.seqs -- j ≥ rp: 1 if j - rp = i else 0
          [ .op (.sub 57 52 13),
            .ite 57 50
              (.ite 50 57 (.op (.const 56 1)) (.op (.const 56 0)))
              (.op (.const 56 0)) ]),
      .op (.mul 54 50 16),
      .op (.add 54 54 52),
      .op (.const 59 3),
      .op (.add 54 54 59),
      storeGuest 54 56 ]

def writeAdStmt : Stmt := for2D 15 16 writeAdBody

def writeHdBody : Stmt :=
  Stmt.seqs
    [ .op (.sub 59 14 5), -- R[59] = Np - 1
      .ite 50 59
        (Stmt.seqs -- i < Np: (if i < n then u[i] else 0) + colSum[i] * Ud
          [ .op (.sub 60 11 5), -- R[60] = n - 1
            .ite 50 60
              (Stmt.seqs [.op (.add 54 25 50), .op (.load 56 54)])
              (.op (.const 56 0)),
            .op (.add 54 28 50),
            .op (.load 57 54),
            .op (.mul 57 57 34),
            .op (.add 56 56 57) ])
        (.op (.add 56 34 34)), -- i ≥ Np: 2 * Ud
      .op (.mul 54 15 16),
      .op (.add 54 54 50),
      .op (.const 59 3),
      .op (.add 54 54 59),
      storeGuest 54 56 ]

def writeHdStmt : Stmt := for1D 15 writeHdBody

def writeWdBody : Stmt :=
  Stmt.seqs
    [ .op (.sub 59 13 5), -- R[59] = rp - 1
      .ite 50 59
        (Stmt.seqs [.op (.add 54 27 50), .op (.load 56 54), .op (.sub 56 6 56)])
        (.op (.const 56 0)),
      .op (.mul 54 15 16),
      .op (.add 54 54 15),
      .op (.add 54 54 50),
      .op (.const 59 3),
      .op (.add 54 54 59),
      storeGuest 54 56 ]

def writeWdStmt : Stmt := for1D 16 writeWdBody

def writeDualGuestStmt : Stmt :=
  Stmt.seqs [writeGuestHeaderStmt, writeAdStmt, writeHdStmt, writeWdStmt]

end CongruencyTURam.M03Row
end
section
open CongruencyTURam.M03VecOps CongruencyTURam.M03Layout
open Matrix CongruencyTU CongruencyTU.M03 CongruencyTU.M03.RowTraceBounds
set_option autoImplicit false
namespace CongruencyTURam.M03Row
def rowValueQueryStmt (Pval : Program) : Stmt :=
  Stmt.seqs
    [ maxAbsStmt 25 11 50 51 54 56 57 33,
      .op (.mul 34 13 33),
      sumVecStmt 25 11 50 51 54 56 35,
      writeDualGuestStmt,
      CallS.sim 40 Pval,
      .op (.add 54 40 47),
      .op (.load 36 54),
      .op (.mul 58 34 20),
      .op (.sub 58 58 36),
      .op (.mul 59 19 35),
      .op (.sub 37 58 59) ]

def rowQueryCost {k n : ℕ} (Y : RowLay k n) (Pval : Program) (K : ℕ) : ℕ :=
  n * 17 + Y.rd * (Y.Nd * 22 + 28) + Y.Nd * 17 + (K + 1) * (3 * Pval.length + 20) + 42

end CongruencyTURam.M03Row
end
section
open CongruencyTURam.M03VecOps CongruencyTURam.M03Layout
open Matrix CongruencyTU CongruencyTU.M03 CongruencyTU.M03.RowTraceBounds
set_option autoImplicit false
namespace CongruencyTURam.M03Row
def rowConstInitStmt : Stmt :=
  Stmt.seqs
    [ .op (.const 3 63), .op (.const 5 1), .op (.const 6 0), .op (.const 7 2), .op (.const 31 1) ]

def rowHeaderCalcStmt : Stmt :=
  Stmt.seqs
    [ .op (.mul 12 10 11),
      .op (.add 13 10 11),
      .op (.add 14 11 13),
      .op (.add 15 14 13),
      .op (.add 16 13 15),
      .op (.mul 17 15 16), .op (.add 17 17 15), .op (.add 17 17 16), .op (.add 17 17 7),
      .op (.const 22 64), .op (.mul 22 22 2),
      .op (.add 23 22 12),
      .op (.add 24 23 10),
      .op (.add 25 24 11),
      .op (.add 26 25 11),
      .op (.mul 59 13 14), .op (.add 27 26 59),
      .op (.add 28 27 13),
      .op (.add 29 28 14),
      .op (.add 30 29 11),
      .op (.add 47 11 5) ]

def rowInitStmt : Stmt :=
  Stmt.seqs
    [ Stmt.block (prologueList 63 6 2),
      rowConstInitStmt,
      readStmt 2 3 1 31 10,
      .op (.const 31 2),
      readStmt 2 3 1 31 11,
      rowHeaderCalcStmt,
      .op (.const 31 3),
      copyInputStmt 31 22 12 50 51 54 56,
      .op (.add 31 31 12),
      copyInputStmt 31 23 10 50 51 54 56,
      .op (.add 31 31 10),
      copyInputStmt 31 24 11 50 51 54 56 ]

def rowPrepStmt : Stmt :=
  Stmt.seqs
    [ maxAbsStmt 23 10 50 51 54 56 57 18,
      .op (.mul 19 11 18),
      rowPerturbStmt 24 25 11 50 51 52 53 54 56,
      buildApStmt,
      buildHpStmt,
      sumVecStmt 27 13 50 51 54 56 20,
      .op (.sub 20 6 20),
      buildColSumStmt ]

def rowPrepCost {k n : ℕ} (Y : RowLay k n) : ℕ :=
  k * (n * 6 + 27) + n * 22 + Y.rp * (Y.Np * 27 + 12) + Y.Np * 10 + 39

end CongruencyTURam.M03Row
end
section
open CongruencyTURam.M03VecOps CongruencyTURam.M03Emit CongruencyTURam.M03Layout
open Matrix CongruencyTU CongruencyTU.M03 CongruencyTU.M03.RowTraceBounds
set_option autoImplicit false
namespace CongruencyTURam.M03Row
def rowQueryBody (Pval : Program) : Stmt :=
  Stmt.seqs
    [ .op (.add 39 25 32),
      .op (.load 56 39),
      .op (.add 56 56 5),
      .op (.store 39 56),
      .op (.add 40 30 32),
      .op (.add 40 40 5),
      rowValueQueryStmt Pval,
      .op (.sub 56 37 21),
      .op (.add 54 29 32),
      .op (.store 54 56),
      .op (.load 56 39),
      .op (.sub 56 56 5),
      .op (.store 39 56) ]

def rowQueryLoopStmt (Pval : Program) : Stmt :=
  Stmt.seqs
    [ .op (.copy 40 30),
      rowValueQueryStmt Pval,
      .op (.copy 21 37),
      .op (.sub 38 11 5),
      forUp 32 38 (rowQueryBody Pval) ]

def rowHostStmt (Pval : Program) : Stmt :=
  Stmt.seqs
    [ rowInitStmt,
      rowPrepStmt,
      rowQueryLoopStmt Pval,
      emitTwoVecStmt 11 29 ]

def rowLoopCost {k n : ℕ} (Y : RowLay k n) (Pval : Program) (Kmax : ℕ) : ℕ :=
  (n + 1) * (rowQueryCost Y Pval Kmax + 15) + 6

def rowHostCost {k n : ℕ} (Y : RowLay k n) (Pval : Program) (Kmax : ℕ) : ℕ :=
  (prologueList 63 6 2).length + 49 + Y.L * 10 + rowPrepCost Y + rowLoopCost Y Pval Kmax + (n * 8 + 23)

end CongruencyTURam.M03Row
end
section
open CongruencyTURam.M03VecOps CongruencyTURam.M03Emit CongruencyTURam.M03Layout
open Matrix Polynomial CongruencyTU CongruencyTU.M03 CongruencyTU.M03.RowTraceBounds
set_option autoImplicit false
namespace CongruencyTURam.M03Row
noncomputable def rowTimePoly (Pval : Program) (pval : Polynomial ℕ) : Polynomial ℕ :=
  let Kpoly : Polynomial ℕ := pval.comp dualParamPoly
  let Qpoly : Polynomial ℕ :=
    C 264 * X ^ 2 + C 169 * X + C 57 + (Kpoly + C 1) * C (3 * Pval.length + 20)
  C ((prologueList 63 6 2).length + 117) + C 99 * X + C 60 * X ^ 2 + (X + C 1) * Qpoly

noncomputable def rowBitPoly (Pval : Program) (qval : Polynomial ℕ) : Polynomial ℕ :=
  qval.comp dualBitPoly + C 6 * X + C (Call.mag Pval + 20)

end CongruencyTURam.M03Row
end


