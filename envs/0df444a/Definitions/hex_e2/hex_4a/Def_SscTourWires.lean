-- Prove2me | Definitions.hex_e2.hex_4a.Def_SscTourWires
-- name    : SscTourWires
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:30:33.110693+00:00
-- url     : https://prove2.me/theorems/e24a966a-f9fe-5206-9884-05aaf64f3973
-- title:
--   Connecting copies of a block
-- statement:
--   Route the same subset code to two groups, identify its input ports and compute row and column arities.

import Definitions.hex_1b.hex_98.Def_SscGridBits
import Definitions.hex_6b.hex_b7.Def_SscGridWireWord

namespace Ssc.TourWires

open D1 WordCode WordFunction SetMask GridPorts Segments GridWireWord

def cell (z : ℕ) (f : Widths) (p q : ℕ) := f p q+(if p=q then rowSize z f p else 0)
def direct (f : Widths) (p q : ℕ) (w : List Bool) := BlockDigits.slice w 0 (f p q)
def copy (z : ℕ) (f : Widths) (p q : ℕ) (diagonal : List Bool) :=
  BlockDigits.slice diagonal (f p p+offset (f p) q) (f p q)
def left (z : ℕ) (f : Widths) (p q : ℕ) (wires : List Bool) :=
  BlockDigits.slice wires (offset (cell z f p) q) (cell z f p q)
def right (z : ℕ) (f : Widths) (p q : ℕ) (wires : List Bool) :=
  BlockDigits.slice wires (offset (fun j=>cell z f j q) p) (cell z f p q)
def build (z : ℕ) (xs : ℕ→ℕ→List Bool) (p q : ℕ) := xs p q++(if p=q then concat z (xs p) else [])

theorem source {z : ℕ} {f : Widths} (x : Fin (total z (cell z f))→Bool) (p q : Fin z) :
    left z f p.val q.val ((ports _ (row z (cell z f) p.val)).map x)=bits x p.val q.val := GridBits.rowSlice x p q
theorem target {z : ℕ} {f : Widths} (x : Fin (total z (cell z f))→Bool) (p q : Fin z) :
    right z f p.val q.val ((ports _ (column z (cell z f) q.val)).map x)=bits x p.val q.val := GridBits.columnSlice x p q

theorem builtLen {z : ℕ} {f : Widths} (xs : ℕ→ℕ→List Bool) (len : ∀p q,(xs p q).length=f p q) (p q : ℕ) :
    (build z xs p q).length=cell z f p q := by
  by_cases same : p=q <;> simp [build,cell,same,Segments.length,len,rowSize]

theorem primary {z : ℕ} {f : Widths} (xs : ℕ→ℕ→List Bool) (len : ∀p q,(xs p q).length=f p q) (p q : ℕ) :
    direct f p q (build z xs p q)=xs p q := by
  simp [direct,build,BlockDigits.slice,←len]

theorem duplicate {z : ℕ} {f : Widths} (xs : ℕ→ℕ→List Bool) (len : ∀p q,(xs p q).length=f p q) {p q : ℕ} (hq : q<z) :
    copy z f p q (build z xs p p)=xs p q := by
  have seg := select (xs p) hq
  simp only [len] at seg
  simp only [copy,build,ite_true,BlockDigits.slice,←len p p,List.drop_length_add_append]
  exact seg

theorem leftBound (z : ℕ) (f : Widths) (p : ℕ) (hp : p<z) :
    (row z (cell z f) p).length=2*rowSize z f p := by
  rw [rowEq,List.length_map,List.length_range]
  unfold rowSize cell offset
  rw [Finset.sum_add_distrib]
  simp [Finset.mem_range.mpr hp,rowSize,offset,two_mul]

theorem amount (z : ℕ) (f : Widths) : total z (cell z f)=2*total z f := by
  have rows {p : ℕ} (hp : p<z) : rowSize z (cell z f) p=2*rowSize z f p := by
    simpa only [rowEq,List.length_map,List.length_range] using leftBound z f p hp
  unfold total offset
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p hp=>rows (Finset.mem_range.mp hp))

theorem rightBound (z : ℕ) (f : Widths) (q : ℕ) (hq : q<z) :
    (column z (cell z f) q).length=offset (fun j=>f j q) z+rowSize z f q := by
  rw [column,Segments.length]
  simp only [unitSlots,List.length_map,List.length_range,cell,offset,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single q]
  · simp
  · intro x _ ne;simp [ne]
  · intro out;exact (out (Finset.mem_range.mpr hq)).elim

variable {b : ℕ} {f : List Bool→Widths} (F : WidthCode f)
variable {ctx w : Store b→List Bool} {z p q : Store b→ℕ}

noncomputable def cellCode (C : Routine ctx) (Z : Number z) (P : Number p) (Q : Number q) :
    Number (fun s=>cell (z s) (f (ctx s)) (p s) (q s)) := by
  let extra : Number (fun s=>if p s=q s then rowSize (z s) (f (ctx s)) (p s) else 0) := by
    apply (whenTrue (eqTest P Q) (rowWidth F C P Z) (constant 0)).convert
    intro s;by_cases eq : p s=q s <;> simp [eq]
  exact plus (F C P Q) extra
noncomputable def copyCode (C : Routine ctx) (P : Number p) (Q : Number q) (W : Routine w) :
    Routine (fun s=>copy 0 (f (ctx s)) (p s) (q s) (w s)) :=
  BlockDigits.sliceCode W (plus (F C P P) (rowWidth F C P Q)) (F C P Q)
def directCode (C : Routine ctx) (P : Number p) (Q : Number q) (W : Routine w) :
    Routine (fun s=>direct (f (ctx s)) (p s) (q s) (w s)) := BlockDigits.sliceCode W (constant 0) (F C P Q)

end Ssc.TourWires


