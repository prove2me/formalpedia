-- Prove2me | Definitions.hex_f2.hex_1a.Def_SscTourMetric
-- name    : SscTourMetric
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:43:49.398252+00:00
-- url     : https://prove2.me/theorems/f21ac134-98ba-527d-9ba2-6feadde85245
-- title:
--   Bit costs of the hierarchy
-- statement:
--   Bound binomial rank widths per layer and sum the bounds over the levels of the tour hierarchy.

import Definitions.hex_bd.hex_03.Def_SscTourPart
import Definitions.hex_e2.hex_4a.Def_SscTourWires
import Definitions.hex_35.hex_68.Def_SscGridBounds
import Mathlib.Algebra.BigOperators.Intervals

namespace Ssc.TourMetric

open GridPorts Segments TourHierarchy

abbrev ChooseBound := ∀(a r B : ℕ),0<r → r≤a → 3*a≤r*B → a.choose r≤B^r
def units (A r : ℕ→Widths) (i : ℕ) : Widths := fun p q=>BlockDigits.width (A i p q) (r i p q)
def widths (h : ℕ) (A r : ℕ→Widths) : Widths := fun p q=>offset (fun i=>units A r i p q) (h+1)

theorem transpose (n m : ℕ) (f : ℕ→ℕ→ℕ) : offset (fun j=>offset (f j) m) n=offset (fun i=>offset (fun j=>f j i) n) m :=
  Finset.sum_comm
theorem swap {h z : ℕ} (A r : ℕ→Widths) : total z (widths h A r)=offset (fun i=>total z (units A r i)) (h+1) := by
  unfold total rowSize widths
  calc
    _ = offset (fun p=>offset (fun i=>offset (units A r i p) z) (h+1)) z := offsetEq (fun p _=>transpose z (h+1) (fun q i=>units A r i p q))
    _ = _ := transpose .. 

theorem six {s : ℕ} (pos : 0<s) : 6*s≤2^(3*s) := by
  cases s with
  | zero => omega
  | succ s =>
    induction s with
    | zero => decide
    | succ s ih =>
      have d : 3*(s+1+1)=3*(s+1)+3 := by omega
      rw [d,pow_add]
      omega

theorem refined (choose : ChooseBound) {h i a d b : ℕ} (hi : i≤h)
    (cap : TourHierarchy.slots h i≤a) (bound : a≤vertices h*d^(stride i)) (power : d≤2^b) :
    Nat.clog 2 (a.choose (TourHierarchy.slots h i))≤(3+b)*limit h := by
  let t := TourHierarchy.slots h i
  let s := stride i
  have posT : 0<t := Nat.two_pow_pos _
  have posS : 0<s := stridePos _
  have prod : t*s=limit h := slotsMul hi
  have one := Nat.mul_pos posT posS
  have fit : vertices h≤2*(t*s) := by change limit h+1≤_;omega
  have ratio : 3*a≤t*((6*s)*d^s) := calc
    _ ≤ 3*((2*(t*s))*d^s) := Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul_right _ fit))
    _ = _ := by ring
  have bnd : (6*s)*d^s≤2^((3+b)*s) := calc
    _ ≤ 2^(3*s)*(2^b)^s := Nat.mul_le_mul (six posS) (Nat.pow_le_pow_left power _)
    _ = _ := by rw [←pow_mul,←pow_add,add_mul]
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).2
  calc
    _ ≤ ((6*s)*d^s)^t := choose a t _ posT cap ratio
    _ ≤ (2^((3+b)*s))^t := Nat.pow_le_pow_left bnd _
    _ = _ := by rw [←pow_mul,←prod];congr 1;ring

theorem coarseBlock {A r N P : ℕ} (size : A≤N^3) (p : N≤2^P) : BlockDigits.width A r≤(3*P)*r := by
  have cap : A≤2^(3*P) := size.trans ((Nat.pow_le_pow_left p 3).trans_eq (by rw [←pow_mul,Nat.mul_comm P 3]))
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).2
  rw [pow_mul];exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left cap _)

theorem sumProd (n c : ℕ) (f g : ℕ→ℕ) (b : ∀i<n,f i≤c*g i) : offset f n≤c*offset g n := by
  unfold offset
  rw [Finset.mul_sum];exact Finset.sum_le_sum (fun i h=>b i (Finset.mem_range.mp h))

theorem level {h z i d b P : ℕ} (A r : ℕ→Widths) (choose : ChooseBound) (hi : i≤h)
    (valid : TourPart.Valid (vertices h) h z A r)
    (p : vertices h≤2^P) (pow : d≤2^b)
    (bound : total z (A i)≤min ((vertices h)^3) (vertices h*d^(stride i))) :
    total z (units A r i)≤min (3*P*TourHierarchy.slots h i) (z*z+(3+b)*limit h) := by
  obtain ⟨caps,same,_,_⟩ := valid i hi
  have cap (p q : ℕ) (hp : p<z) (hq : q<z) : A i p q≤total z (A i) :=
    (Finset.single_le_sum (f:=A i p) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr hq)).trans
      (Finset.single_le_sum (f:=rowSize z (A i)) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr hp))
  apply le_min
  · rw [←same]
    exact sumProd z _ _ _ (fun p_ hp=>sumProd z _ _ _ (fun q hq=>coarseBlock ((cap p_ q hp hq).trans (le_trans bound (Nat.min_le_left ..))) p))
  · have allowed : total z (r i)≤total z (A i) := Finset.sum_le_sum (fun p hp=>Finset.sum_le_sum (fun q hq=>caps p (Finset.mem_range.mp hp) q (Finset.mem_range.mp hq)))
    have small := GridBounds.size z (A i) (r i) caps
    rw [same] at allowed small
    exact small.trans (Nat.add_le_add_left (refined choose hi allowed (bound.trans (Nat.min_le_right ..)) pow) _)

theorem geometric (n : ℕ) : offset (fun j=>2^j) n+1=2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [next,pow_succ];omega

theorem sumSplit (h P b z : ℕ) (cost : ℕ→ℕ) (per : ∀i≤h,cost i≤min (3*P*TourHierarchy.slots h i) (z*z+(3+b)*limit h)) :
    offset cost (h+1)≤Nat.clog 2 P*(z*z+(3+b)*limit h)+3*limit h := by
  let t := Nat.clog 2 P
  let base := z*z+(3+b)*limit h
  have front (n : ℕ) (hn : n≤h+1) : offset cost n≤n*base := by
    calc
      _ ≤ ∑ _j∈Finset.range n,base := Finset.sum_le_sum (fun j hj=>(per j (by have := Finset.mem_range.mp hj;omega)).trans (Nat.min_le_right ..))
      _ = _ := by simp
  by_cases before : h+1≤t
  · exact (front _ le_rfl).trans ((Nat.mul_le_mul_right _ before).trans (Nat.le_add_right ..))
  · have ht : t≤h := by omega
    let v := h+1-t
    have split : t+v=h+1 := by dsimp [v];omega
    have tail (j : ℕ) (hj : j<v) : cost (t+j)≤3*P*2^(v-1-j) := by
      have ij : t+j≤h := by omega
      have ix : h-(t+j)=v-1-j := by dsimp [v];omega
      simpa only [TourHierarchy.slots,ix] using (per _ ij).trans (Nat.min_le_left ..)
    have sumPow : offset (fun j=>2^(v-1-j)) v≤2^v := by
      have same := Finset.sum_range_reflect (fun j=>2^j) v
      change _≤2^v
      change (∑j∈Finset.range v,(2:ℕ)^(v-1-j))≤2^v
      rw [same];have all := geometric v;change offset (fun j=>2^j) v≤2^v;omega
    have tail_ := sumProd v (3*P) (fun j=>cost (t+j)) (fun j=>2^(v-1-j)) tail
    have precise : 3*P*2^v≤3*limit h := by
      calc
        _ ≤ 3*(2^t)*2^v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1<2) _))
        _ = _ := by rw [Nat.mul_assoc,←pow_add,split];rfl
    have accum : offset cost (h+1)=offset cost t+offset (fun j=>cost (t+j)) v := by
      unfold offset;rw [←split,Finset.sum_range_add]
    rw [accum]
    exact Nat.add_le_add (front _ (by omega)) (tail_.trans ((Nat.mul_le_mul_left _ sumPow).trans precise))

end Ssc.TourMetric


