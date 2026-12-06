-- Prove2me | Definitions.hex_81.hex_af.Def_SscGridScale
-- name    : SscGridScale
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:31.338973+00:00
-- url     : https://prove2.me/theorems/81af6b3a-1ce5-5eb9-aed1-e8d62f77f07b
-- title:
--   Admissible scale of a constraint network
-- statement:
--   Choose a computable scale that handles all inputs and prove the smaller scale suffices when the arity bound holds.

import Definitions.hex_35.hex_68.Def_SscGridBounds
import Definitions.hex_6b.hex_b7.Def_SscGridWireWord

namespace Ssc.GridScale

open D1 WordCode WordFunction SetMask GridWireWord GridPorts Segments

def colSize (z : ℕ) (f : Widths) (q : ℕ) := offset (fun p=>f p q) z
def base (n z : ℕ) (f : Widths) := max 2 (max z (max n (total z f)))
def bad (z : ℕ) (f : Widths) (s j : ℕ) := decide (s^9<(rowSize z f j)^10) || decide (s^9<(colSize z f j)^10)
def scale (n z : ℕ) (f : Widths) :=
  let s := base n z f
  if tally z (bad z f s)=0 then s else s^2

theorem degree {a s : ℕ} (h : a^10≤s^9) : a≤⌈(s:ℝ)^(9/10:ℝ)⌉₊ := by
  have bound : (a:ℝ)≤(s:ℝ)^(9/10:ℝ) := by
    apply (Real.rpow_le_rpow_iff (by positivity : (0:ℝ)≤a) (by positivity : (0:ℝ)≤(s:ℝ)^(9/10:ℝ)) (by norm_num : (0:ℝ)<10)).mp
    rw [←Real.rpow_mul (by positivity),show (9/10:ℝ)*10=9 by norm_num]
    norm_cast
  exact_mod_cast bound.trans (Nat.le_ceil _)

theorem rawBounds (z : ℕ) (f : Widths) (j : Fin z) : rowSize z f j.val≤total z f ∧ colSize z f j.val≤total z f := by
  constructor
  · exact Finset.single_le_sum (f:=rowSize z f) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr j.isLt)
  · exact Finset.sum_le_sum (s:=Finset.range z) (fun p _=>Finset.single_le_sum (f:=f p) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr j.isLt))

theorem wide (n z : ℕ) (f : Widths) : base n z f≤scale n z f := by
  dsimp only [scale]
  split
  · rfl
  · have b : 1≤base n z f := (by decide : 1≤2).trans (le_max_left ..)
    simpa [pow_two] using Nat.mul_le_mul_left (base n z f) b

theorem eligible (n z : ℕ) (f : Widths) (L R : Fin z→List Bool) : Admissible 2 2 (input (scale n z f) z f L R) := by
  let s := scale n z f
  let a := base n z f
  have high : 2≤a := le_max_left ..
  have e : total z f≤a := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have zle : z≤a := (le_max_left ..).trans (le_max_right ..)
  have larger : a≤s := wide n z f
  have limits {j : Fin z} (b : ℕ) (rb : b=rowSize z f j.val ∨ b=colSize z f j.val) : b^10≤s^9 := by
    change b^10≤(if tally z (bad z f a)=0 then a else a^2)^9
    split
    · rename_i good
      have local_ := (tallyZero _).1 good j
      simp only [bad,Bool.or_eq_false_iff,decide_eq_false_iff_not,not_lt] at local_
      exact rb.elim (fun h=>h ▸ local_.1) (fun h=>h ▸ local_.2)
    · have bsmall : b≤a := rb.elim (fun h=>h ▸ (rawBounds z f j).1.trans e) (fun h=>h ▸ (rawBounds z f j).2.trans e)
      rw [←pow_mul]; exact (Nat.pow_le_pow_left bsmall 10).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have degreeRows (p : Fin z) : (GridPorts.ports (total z f) (row z f p.val)).length≤⌈(s:ℝ)^(9/10:ℝ)⌉₊ := by
    refine (List.length_filterMap_le (promote (total z f)) _).trans ?_
    rw [rowEq,List.length_map,List.length_range]
    exact degree (limits (j:=p) _ (.inl rfl))
  have degreeCols (q : Fin z) : (GridPorts.ports (total z f) (column z f q.val)).length≤⌈(s:ℝ)^(9/10:ℝ)⌉₊ := by
    refine (List.length_filterMap_le (promote (total z f)) _).trans ?_
    rw [column,Segments.length]
    simp only [unitSlots,List.length_map,List.length_range]
    exact degree (limits (j:=q) _ (.inr rfl))
  obtain ⟨left,right⟩ := partitions s z f L R
  have vertexBound : z+z≤(s+2)^2 := by nlinarith
  refine ⟨high.trans larger,by simp [input],?_,le_rfl,?_,?_,vertexBound,left,right,?_⟩
  · change total z f+1≤2*s; omega
  · change 1≤2*s; omega
  · change total z f≤2*s; omega
  · rintro (p|q)
    · exact degreeRows p
    · exact degreeCols q

theorem precise (n z : ℕ) (f : Widths) (h : ∀j : Fin z,(rowSize z f j.val)^10≤(base n z f)^9 ∧
    (colSize z f j.val)^10≤(base n z f)^9) : scale n z f=base n z f := by
  apply if_pos
  apply (tallyZero _).2
  intro j; obtain ⟨a,b⟩ := h j; simp [bad,Nat.not_lt_of_le a,Nat.not_lt_of_le b]

variable {b : ℕ} {a : Store b→List Bool} {n z : Store b→ℕ} {f : List Bool→Widths} (W : WidthCode f)

noncomputable def baseCode (A : Routine a) (N : Number n) (Z : Number z) : Number (fun x=>base (n x) (z x) (f (a x))) :=
  larger (constant 2) (larger Z (larger N (rowOffset W A Z Z)))

noncomputable def code (A : Routine a) (N : Number n) (Z : Number z) : Number (fun x=>scale (n x) (z x) (f (a x))) := by
  let s := baseCode W A N Z
  let cap := lift (fixedPower s 9)
  let j := headIndex b
  let row := rowWidth W (lift A) j (lift Z)
  let col := colWidth W (lift A) j (lift Z)
  let good := none (disj (CoverTests.strict cap (fixedPower row 10)) (CoverTests.strict cap (fixedPower col 10))) Z
  apply (whenTrue good s (fixedPower s 2)).convert
  intro x
  simp only [scale,bad,Fin.tail_cons,Fin.cons_zero,lengthNat,decide_eq_true_eq]
  let t := base (n x) (z x) (f (a x))
  let good := tally (z x) (bad (z x) (f (a x)) t)=0
  change (if good then natWord t else natWord (t^2))=natWord (if good then t else t^2)
  by_cases h : good <;> simp [h]

end Ssc.GridScale


