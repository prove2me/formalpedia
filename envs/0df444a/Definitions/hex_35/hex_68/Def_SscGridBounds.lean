-- Prove2me | Definitions.hex_35.hex_68.Def_SscGridBounds
-- name    : SscGridBounds
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:30:13.358511+00:00
-- url     : https://prove2.me/theorems/356803c6-ab93-5950-9375-9f3234574fd8
-- title:
--   Bounds on the number of block variables
-- statement:
--   The product of binomial coefficients bounds the joint space of choices and provides row and column arity bounds.

import Definitions.hex_54.hex_4b.Def_SscGridPorts
import Mathlib.Data.Nat.Choose.Vandermonde

namespace Ssc.GridBounds

open GridPorts Segments

theorem combine (a b u v : ℕ) : a.choose u*b.choose v≤(a+b).choose (u+v) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f:=fun ij : ℕ×ℕ=>a.choose ij.1*b.choose ij.2) (fun _ _=>Nat.zero_le _)
    (show (u,v)∈Finset.antidiagonal (u+v) by simp)

theorem powerClog {c : ℕ} (hc : 0<c) : 2^Nat.clog 2 c≤2*c := by
  cases eq : Nat.clog 2 c with
  | zero => simp;omega
  | succ j =>
    have small : j<Nat.clog 2 c := by omega
    have lt_ := Nat.pow_lt_of_lt_clog small
    rw [pow_succ];omega

theorem aggregate {α : Type} [DecidableEq α] (s : Finset α) (a r : α→ℕ)
    (valid : ∀i∈s,r i≤a i) :
    2^(s.sum (fun i=>BlockDigits.width (a i) (r i))) ≤ 2^s.card*(s.sum a).choose (s.sum r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s fresh ih =>
    have hi := valid i (Finset.mem_insert_self ..)
    have bound := ih (fun j hj=>valid j (Finset.mem_insert_of_mem hj))
    have first := powerClog (Nat.choose_pos hi)
    simp only [Finset.sum_insert fresh,Finset.card_insert_of_notMem fresh,pow_add,pow_succ]
    calc
      _ ≤ (2*(a i).choose (r i)) * (2^s.card*(s.sum a).choose (s.sum r)) :=
        Nat.mul_le_mul first bound
      _ = (2^s.card*2)*((a i).choose (r i)*(s.sum a).choose (s.sum r)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (combine ..)

theorem size (z : ℕ) (a r : Widths) (valid : ∀p<z,∀q<z,r p q≤a p q) :
    total z (fun p q=>BlockDigits.width (a p q) (r p q))≤z*z+Nat.clog 2 ((total z a).choose (total z r)) := by
  let coords := (Finset.range z) ×ˢ (Finset.range z)
  have ok (ij : ℕ×ℕ) (h : ij∈coords) : r ij.1 ij.2≤a ij.1 ij.2 :=
    valid _ (Finset.mem_range.mp (Finset.mem_product.mp h).1) _ (Finset.mem_range.mp (Finset.mem_product.mp h).2)
  have pairs (g : Widths) : coords.sum (fun ij=>g ij.1 ij.2)=total z g := by
    simp only [coords,Finset.sum_product]; rfl
  have card : coords.card=z*z := by simp [coords]
  have h := aggregate coords (fun ij=>a ij.1 ij.2) (fun ij=>r ij.1 ij.2) ok
  rw [pairs (fun i j=>BlockDigits.width (a i j) (r i j)),pairs a,pairs r,card] at h
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1<2) _))

theorem columnBlock (e r cap : ℕ) (h : e≤cap) :
    BlockDigits.width e r≤Nat.clog 2 cap*r := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).2
  rw [pow_mul]
  exact (Nat.choose_le_pow e r).trans (Nat.pow_le_pow_left (h.trans (Nat.le_pow_clog (by decide : 1<2) _)) r)

theorem rowArity (z : ℕ) (a r : Widths) (p : ℕ) :
    (GridPorts.row z (fun i j=>BlockDigits.width (a i j) (r i j)) p).length≤rowSize z a p := by
  rw [rowEq,List.length_map,List.length_range]
  exact Finset.sum_le_sum (s:=Finset.range z) (fun j _=>BlockDigits.widthLe (a p j) (r p j))

theorem columnArity (z : ℕ) (a r : Widths) (q cap : ℕ) (h : ∀p<z,a p q≤cap) :
    (GridPorts.column z (fun i j=>BlockDigits.width (a i j) (r i j)) q).length≤
      Nat.clog 2 cap*offset (fun p=>r p q) z := by
  rw [GridPorts.column,Segments.length,offset,offset,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  simp only [unitSlots,List.length_map,List.length_range]
  exact columnBlock _ _ _ (h _ (Finset.mem_range.mp hp))

end Ssc.GridBounds


