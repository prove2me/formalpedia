-- Prove2me | Definitions.hex_bd.hex_1d.Def_SscTourGeometry
-- name    : SscTourGeometry
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:44:54.675383+00:00
-- url     : https://prove2.me/theorems/bd1d31ee-7648-5dcb-966c-83b50464d6b4
-- title:
--   Network scale and predicate arities
-- statement:
--   Bound the number of network variables and the arity of every local predicate for accepted quota vectors.

import Definitions.hex_b1.hex_2e.Def_SscTourLogRoom
import Definitions.hex_f2.hex_1a.Def_SscTourMetric
import Definitions.hex_32.hex_36.Def_SscTourNative
import Definitions.hex_c3.hex_0a.Def_SscCoverGridFigures
import Definitions.hex_b1.hex_3c.Def_SscCoverWindow

set_option maxHeartbeats 1600000

namespace Ssc.TourGeometry

open TourHierarchy TourPool TourFields TourMetric GridPorts Segments TourWires GridScale CoverGrowth

theorem layers (h : ℕ) : h+1≤CoverGuess.precision (vertices h) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  exact (show 2^(h+1)≤vertices h+1 by change limit h≤limit h+1+1;omega).trans (Nat.le_pow_clog (by decide : 1<2) _)

theorem sizeEq {h i : ℕ} (hi : i≤h) (E : Arcs (vertices h)) (z : ℕ) (w : List Bool) (p q : ℕ) :
    TourFields.sizeOf (key (vertices h) h z (TourReach.word E) w) i p q=TourPart.amount (domain E i) z p q := by
  let N := vertices h
  let k := key N h z (TourReach.word E) w
  calc
    _ = SetMask.tally (N*(N*N)) (TourPool.flag N z h i p q (TourReach.word E)) := by
      simp only [TourFields.sizeOf,TourFields.count,TourFields.flag,nKey,zKey,hKey,dKey,N]
    _ = (pool N z h i p q (TourReach.word E)).card := WordCode.WordSelection.cardinal ..
    _ = _ := TourPart.cap E hi z p q

theorem rowLength (h z : ℕ) (A r : ℕ→Widths) (p : ℕ) :
    rowSize z (widths h A r) p=offset (fun i=>rowSize z (units A r i) p) (h+1) :=
  transpose z (h+1) (fun q i=>units A r i p q)
theorem colLength (h z : ℕ) (A r : ℕ→Widths) (q : ℕ) :
    colSize z (widths h A r) q=offset (fun i=>colSize z (units A r i) q) (h+1) :=
  transpose z (h+1) (fun p i=>units A r i p q)

theorem sumConstant (f : ℕ→ℕ) (i c : ℕ) (per : ∀j < i,f j≤c) : offset f i≤ i*c :=
  (Finset.sum_le_sum (s:=Finset.range i) (g:=fun _=>c) (fun j hj=>per j (Finset.mem_range.mp hj))).trans_eq (by simp)

theorem arities {N h z P : ℕ} (A r : ℕ→Widths) (valid : TourPart.Valid N h z A r)
    (cap : ∀i≤h,∀p<z,∀q<z,A i p q≤N^3) (Npow : N≤2^P) (g : Fin z) :
    let f := widths h A r
    rowSize z (TourWires.cell z f) g.val≤2*((h+1)*(3*P*(N/z+1))) ∧ colSize z (TourWires.cell z f) g.val≤2*((h+1)*(3*P*(N/z+1))) := by
  intro f
  let b := 3*P*(N/z+1)
  have rowBound : rowSize z f g.val≤(h+1)*b := by
    rw [show rowSize z f g.val=_ from rowLength h z A r g.val]
    apply sumConstant
    intro i hi
    have local_ := (valid i (by omega)).2.2.1 g.val g.isLt
    exact (sumProd z _ (units A r i g.val) (r i g.val) (fun q hq=>coarseBlock (cap _ (by omega) g.val g.isLt q hq) Npow)).trans (Nat.mul_le_mul_left _ local_)
  have colBound : colSize z f g.val≤(h+1)*b := by
    rw [show colSize z f g.val=_ from colLength h z A r g.val]
    apply sumConstant
    intro i hi
    have local_ := (valid i (by omega)).2.2.2 g.val g.isLt
    exact (sumProd z _ (fun p=>units A r i p g.val) (fun p=>r i p g.val) (fun p hp=>coarseBlock (cap _ (by omega) p hp g.val g.isLt) Npow)).trans (Nat.mul_le_mul_left _ local_)
  have row := leftBound z f g.val g.isLt
  simp only [rowEq,List.length_map,List.length_range] at row
  have col := rightBound z f g.val g.isLt
  have eql : (column z (TourWires.cell z f) g.val).length=colSize z (TourWires.cell z f) g.val := by simp [column,Segments.length,unitSlots,colSize]
  rw [eql] at col
  change colSize z (TourWires.cell z f) g.val=colSize z f g.val+rowSize z f g.val at col
  exact ⟨row.trans_le (Nat.mul_le_mul_left _ rowBound),col.trans_le (by change _≤2*((h+1)*b);omega)⟩

attribute [local irreducible] TourFields.sizeOf quota TourPool.domain TourNative.scale CoverParameters.groups

theorem scaleBound {h d b : ℕ} (E : Arcs (vertices h)) (deg : ∀a,(TourReach.out E a).card≤d)
    (dPow : d≤2^b) (w : List Bool) (choose : ChooseBound) (big : 2≤vertices h) (large : 4096≤H (vertices h)) :
    let N := vertices h
    let z := CoverParameters.groups N
    let P := CoverGuess.precision N
    let k := key N h z (TourReach.word E) w
    TourQuota.valid k=true → N≤TourNative.scale k ∧ TourNative.scale k≤2*(Nat.clog 2 P*(N+(3+b)*N)+3*N)+N := by
  intro N z P k valid
  let A := TourFields.sizeOf k
  let r := quota k
  let f := widths h A r
  have eqF : TourFields.width k=f := by
    funext p q
    change offset (fun j=>TourFields.unit k j p q) (height k+1)=_
    rw [show height k=h from hKey ..];rfl
  obtain ⟨z4,z2,N9⟩ := groupBounds big large
  change z^2≤N at z2
  change N≤z^9 at N9
  have zN : z≤N := (Nat.le_self_pow (by decide : 2≠0) _).trans z2
  have zp := CoverParameters.groupsPos N
  have zp' : 0<z := zp
  have Npow : N≤2^P := (Nat.le_succ _).trans (Nat.le_pow_clog (by decide : 1<2) _)
  have ok : TourPart.Valid N h z A r := (TourQuota.validIff E z w).1 valid
  have cap (i : ℕ) (hi : i≤h) : total z (A i)≤min (N^3) (N*d^(stride i)) := by
    have exactA : A i=TourPart.amount (domain E i) z := funext (fun p=>funext (fun q=>sizeEq hi E z w p q))
    rw [exactA,TourPart.totalEq _ zp];exact domainSize hi E deg
  have one {i p q : ℕ} (hi : i≤h) (hp : p<z) (hq : q<z) : A i p q≤N^3 :=
    (Finset.single_le_sum (f:=A i p) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr hq)).trans
      ((Finset.single_le_sum (f:=rowSize z (A i)) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr hp)).trans ((cap i hi).trans (Nat.min_le_left ..)))
  have every_ := fun i hi=>TourMetric.level A r choose hi ok Npow dPow (cap i hi)
  have all_ := sumSplit h P b z (fun i=>total z (units A r i)) every_
  rw [←swap] at all_
  change total z f≤_ at all_
  have powLog : (12*P^2)^10≤z := calc
    _ ≤ ((4*P)^2)^10 := Nat.pow_le_pow_left (by nlinarith [sq_nonneg (P:ℤ)]) _
    _ = (4*P)^20 := by rw [←pow_mul]
    _ ≤ _ := room big large
  have headroom (v : Fin z) : (rowSize z (TourWires.cell z f) v.val)^10≤N^9 ∧ (colSize z (TourWires.cell z f) v.val)^10≤N^9 := by
    obtain ⟨rl,cl⟩ := arities A r ok (fun i hi p hp q hq=>one hi hp hq) Npow v
    have size_ : (N/z+1)*z≤2*N := by rw [Nat.add_mul,one_mul];have t := Nat.div_mul_le_self N z;omega
    have bound : (2*((h+1)*(3*P*(N/z+1))))*z≤(12*P^2)*N := calc
      _ = 6*(h+1)*P*((N/z+1)*z) := by ring
      _ ≤ 6*P*P*(2*N) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (layers h))) size_
      _ = _ := by ring
    exact ⟨CoverGridFigures.degree zp N9 ((Nat.mul_le_mul_right _ rl).trans bound) powLog,
      CoverGridFigures.degree zp N9 ((Nat.mul_le_mul_right _ cl).trans bound) powLog⟩
  let base := GridScale.base N z (TourWires.cell z f)
  have nBase : N≤base := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have precise := GridScale.precise N z (TourWires.cell z f) (fun v=>((headroom v).imp (fun a=>a.trans (Nat.pow_le_pow_left nBase _)) (fun a=>a.trans (Nat.pow_le_pow_left nBase _))))
  have exactScale : TourNative.scale k=base := by
    unfold TourNative.scale TourFields.wire
    rw [show n k=N from nKey ..,show TourFields.z k=z from zKey ..,eqF];exact precise
  rw [exactScale]
  have bound : total z f≤Nat.clog 2 P*(N+(3+b)*N)+3*N := by
    have l : limit h≤N := Nat.le_succ _
    exact all_.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (by simpa [pow_two] using z2) (Nat.mul_le_mul_left _ l))) (Nat.mul_le_mul_left _ l))
  have num := TourWires.amount z f
  change total z (TourWires.cell z f)=2*total z f at num
  refine ⟨nBase,?_⟩
  change max 2 (max z (max N (total z (TourWires.cell z f))))≤_
  rw [num]
  omega

end Ssc.TourGeometry


