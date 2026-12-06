-- Prove2me | Definitions.hex_2b.hex_b6.Def_SscNodeDimensions
-- name    : SscNodeDimensions
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:29.257953+00:00
-- url     : https://prove2.me/theorems/2bb615a1-c37f-5f54-86fe-92c1eb00f140
-- title:
--   Resource parameters of a recursive node
-- statement:
--   Compute the phase, grid dimensions, active shifts, mode counts, and child precision from unary tape fields.

import Definitions.hex_95.hex_c2.Def_SscDirectoryPlan
import Definitions.hex_69.hex_ec.Def_SscGlobalModeTape
import Definitions.hex_a7.hex_09.Def_SscChildFrame
import Definitions.hex_3e.hex_7f.Def_SscHermiteIndices

namespace Ssc.D1.NodeDimensions

open WordCode WordFunction WordRecords

def logScale (s : ℕ) := Nat.clog 2 ((s-1)+1)
def half (M a : ℕ) := min (3*M) (2^a)
def span (M a i : ℕ) := min (half M a) (2^(i+1))
def count (M a i p : ℕ) := ChildFrame.keyCount M a*span M a i*p
def multiplicity (u M : ℕ) := (3*M+u-1)/u
def precision (M a u p t : ℕ) := p+8*multiplicity u M*min (half M a) (2^(a-padicValNat 2 t))+8*M*(a+1)
def active (u t : ℕ) := decide (t≠0 ∧ padicValNat 2 t<u)

variable {n : ℕ} {s m a i d u p t : Store n→ℕ}
def log (S : Number s) : Number (fun x=>logScale (s x)) :=
  (size (one (checked UnaryArithmetic.logPlusOne) (PlacementArithmetic.predWord S))).convert
    (fun x=>by simp [logScale,UnaryArithmetic.logPlusOne])

def phase (S : Number s) (D : Number d) : Number (fun x=>phaseWidth (logScale (s x)) (d x)) :=
  (PlacementArithmetic.divPow (quotient (log S) (constant taperDenominator)) (constant 2) D).convert
    (fun x=>by simp [phaseWidth,Nat.div_div_eq_div_mul])

def halfWord (M : Number m) (A : Number a) : Number (fun x=>half (m x) (a x)) :=
  cappedPower (constant 2) A (times (constant 3) M)

def spanWord (M : Number m) (A : Number a) (I : Number i) : Number (fun x=>span (m x) (a x) (i x)) :=
  cappedPower (constant 2) (plus I (constant 1)) (halfWord M A)

def countWord (M : Number m) (A : Number a) (I : Number i) (P : Number p) :
    Number (fun x=>count (m x) (a x) (i x) (p x)) :=
  times (times (ChildFrame.numKeys M A) (spanWord M A I)) P

def multi (U : Number u) (M : Number m) : Number (fun x=>multiplicity (u x) (m x)) :=
  quotient (CoefficientList.pred (plus (times (constant 3) M) U)) U

noncomputable def current (M : Number m) (A : Number a) (U : Number u) (P : Number p) (T : Number t) :
    Number (fun x=>precision (m x) (a x) (u x) (p x) (t x)) := by
  let scale := cappedPower (constant 2) (GridConstruction.difference A (HermiteIndices.level T)) (halfWord M A)
  exact plus (plus P (times (times (constant 8) (multi U M)) scale)) (times (times (constant 8) M) (plus A (constant 1)))

noncomputable def live (U : Number u) (T : Number t) : Truth (fun x=>active (u x) (t x)) := by
  let val := leTest (plus (HermiteIndices.level T) (constant 1)) U
  apply (whenTrue (eqTest T (constant 0)) (literal [false]) val).convert
  intro x; by_cases z : t x=0 <;> simp [active,z,Nat.succ_le_iff]

theorem enough {M a : ℕ} (room : packetCopies M a*4096^a*2^a≤3*M) : 2^a≤3*M :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (by positivity : 0<(4096:ℕ)^a))).trans room

theorem exactHalf {M a : ℕ} (room : packetCopies M a*4096^a*2^a≤3*M) : half M a=2^a :=
  min_eq_right (enough room)

theorem exactSpan {M a : ℕ} (room : packetCopies M a*4096^a*2^a≤3*M) (i : Fin a) : span M a i.val=2^(i.val+1) := by
  rw [span,exactHalf room,min_eq_right (Nat.pow_le_pow_right (by decide) i.isLt)]

theorem exactCount {M a p : ℕ} (room : packetCopies M a*4096^a*2^a≤3*M) (i : Fin a) :
    count M a i.val p=(ModeCoordinates.all (packetCopies M a) a i.val p).size := by
  have small : packetCopies M a*4096^a≤3*M := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans room
  rw [count,ChildFrame.keyCount,min_eq_right small,exactSpan room]; rfl

theorem exactPrec {M a u p : ℕ} (room : packetCopies M a*4096^a*2^a≤3*M) (t : Grid a) :
    precision M a u p t.val=nodePrecision u M p t := by
  rw [precision,exactHalf room,min_eq_right (Nat.pow_le_pow_right (by decide) (Nat.sub_le a _))]; rfl

theorem exactLive {a u : ℕ} (t : Grid a) : active u t.val=true ↔ activeShift u t := by
  simp [active,activeShift,gridLevel,ZMod.val_eq_zero]

end Ssc.D1.NodeDimensions


