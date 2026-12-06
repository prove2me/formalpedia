-- Prove2me | Definitions.hex_49.hex_8b.Def_SscGridSpace
-- name    : SscGridSpace
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:15.964423+00:00
-- url     : https://prove2.me/theorems/498b5134-22fa-5acd-a984-f78ce33e44eb
-- title:
--   Space occupied by sampled rows
-- statement:
--   Bound row tables, individual blocks and the depth-first enumeration frontier by polynomials.

import Definitions.hex_69.hex_20.Def_SscPointFold
import Definitions.hex_06.hex_13.Def_SscFrameCapacity

namespace Ssc.D1.GridSpace

open WordCode WordFunction WordRecords NodeStore NodeFrame NodeMoves Resources

def block (R : ℕ) := R*(R*R)
def pairBytes (R : ℕ) := R*(block R+block R)
def rowBytes (R : ℕ) := R*(2*(2*R+1+pairBytes R)+1)
def queueBytes (R : ℕ) := ModeCursorTape.allowance R (R*R) R
def capacity (R : ℕ) := 64+R+block R+pairBytes R+rowBytes R+queueBytes R+(2*R+R)

theorem polynomial : ∃D,∀R≥2,capacity R≤R^D := by
  let r := Bound.size
  let q := Bound.mul r (.mul r r)
  let p := Bound.mul r (.add q q)
  let tw := fun (a : Bound)=>Bound.add (.mul (.const 2) a) (.const 1)
  let rows := Bound.mul r (tw (.add (tw r) p))
  let inc := Bound.add r (.const 1)
  let all_ := Bound.mul (.mul inc inc) (.add (.mul (.const 10) (.add (.add (.add r (.mul r r)) r) (.const 2))) (.const 1))
  let total := Bound.add (.add (.add (.add (.add (.add (.const 64) r) q) p) rows) all_) (.add (.mul (.const 2) r) r)
  exact total.power

theorem collected (f : ℕ→Word) (n b : ℕ) (small : ∀i<n,(f i).length≤b) : (GridTrace.collected f n).length≤n*b := by
  induction n with
  | zero => simp [GridTrace.collected]
  | succ n ih =>
    have prev := ih (fun i hi=>small i (by omega))
    rw [GridTrace.succ,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add prev (small n (Nat.lt_succ_self n))

theorem tiersSum (m p : ℕ) (pos : 0<p) : (GlobalModeTape.tiers m p).sum≤m*p := by
  induction m with
  | zero => simp [GlobalModeTape.tiers]
  | succ m ih =>
    rw [Nat.succ_mul]
    simpa only [GlobalModeTape.tiers,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,Nat.add_zero] using (show (GlobalModeTape.tiers m p).sum + m%p≤m*p+p from Nat.add_le_add ih (Nat.mod_lt _ pos).le)

theorem frontier {x N t R} (pos : 0<v x N t) (prec : v x N t≤R) (len : count x N t≤R) :
    PointFold.frontierRoom x N t≤queueBytes R := by
  have ht : (PointFold.tiers x N t).length≤R := by simpa [PointFold.tiers,GlobalModeTape.tiers] using len
  have hs : (PointFold.tiers x N t).sum≤R*R := (tiersSum _ _ pos).trans (Nat.mul_le_mul len prec)
  have hb : PointFold.budget x N t≤R := (Nat.sub_le _ _).trans prec
  unfold PointFold.frontierRoom queueBytes ModeCursorTape.allowance
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

variable (x : Parameters) (N : Node) (val : ℕ→ℕ→Word) (R : ℕ)

structure Dimensions : Prop where
  width : x.modulus.length≤R
  levels : x.levels≤R
  shifts : 2*half x N≤R
  points : x.points≤R
  precision : ∀t<2*half x N,v x N t≤R
  samples : ∀t<2*half x N,∀j<x.points,(val t j).length≤block R

theorem blockFit {ell deg p R : ℕ} (a : ell≤R) (b : deg≤R) (c : p≤R) : ell*(deg*p)≤block R :=
  Nat.mul_le_mul a (Nat.mul_le_mul b c)

theorem pairs (size : Dimensions x N val R) {t j : ℕ} (used : t<2*half x N) (bound : j≤x.points) :
    (GridTrace.pairs x N val t j).length≤pairBytes R := by
  apply (collected _ j (block R+block R) ?_).trans (Nat.mul_le_mul_right _ (bound.trans size.points))
  intro i hi
  rw [List.length_append]
  exact Nat.add_le_add (by rw [point,BlockWords.pointLength]; exact blockFit size.levels size.width (size.precision _ used))
    (size.samples t used i (hi.trans_le bound))

theorem rows (size : Dimensions x N val R) {t : ℕ} (used : t≤2*half x N) :
    (GridTrace.rows x N val t).length≤rowBytes R := by
  apply (collected _ t (2*(2*R+1+pairBytes R)+1) ?_).trans (Nat.mul_le_mul_right _ (used.trans size.shifts))
  intro i hi
  have hp := size.precision i (hi.trans_le used)
  have hpairs := pairs x N val R size (hi.trans_le used) le_rfl
  simp only [DirectoryBudget.frameLength,lengthNat,List.length_nil]
  omega

end Ssc.D1.GridSpace


