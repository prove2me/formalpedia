-- Prove2me | Definitions.hex_c3.hex_0a.Def_SscCoverGridFigures
-- name    : SscCoverGridFigures
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:35:25.910863+00:00
-- url     : https://prove2.me/theorems/c30a9d4f-4940-58c2-9c01-a9e6ecc68bd3
-- title:
--   Wire counts and local degrees on feasible guesses
-- statement:
--   The selected column quotas sum to the universe size. The incidence and degree bounds establish the exact scale used by the physical contraction.

import Definitions.hex_0f.hex_96.Def_SscCoverNative

namespace Ssc.CoverGridFigures

open CoverGrid GridPorts Segments

theorem sums (z : ℕ) (a : Widths) :
    total z a=Finset.univ.sum (fun p : Fin z=>Finset.univ.sum (fun q : Fin z=>a p.val q.val)) := by
  calc
    _ = Finset.univ.sum (fun p : Fin z=>rowSize z a p.val) := (Fin.sum_univ_eq_sum_range (rowSize z a) z).symm
    _ = _ := Finset.sum_congr rfl (fun p _=>(Fin.sum_univ_eq_sum_range (a p.val) z).symm)

theorem rowSum (z p : ℕ) (a : Widths) : rowSize z a p=Finset.univ.sum (fun q : Fin z=>a p q.val) :=
  (Fin.sum_univ_eq_sum_range ..).symm
theorem colSum (z q : ℕ) (a : Widths) : GridScale.colSize z a q=Finset.univ.sum (fun p : Fin z=>a p.val q) :=
  (Fin.sum_univ_eq_sum_range ..).symm

theorem degree {a z n v : ℕ} (hz : 0<z) (room : n≤z^9) (scale : a*z≤v*n) (small : v^10≤z) :
    a^10≤n^9 := by
  apply Nat.le_of_mul_le_mul_right (c:=z^10) _ (by positivity)
  calc
    a^10*z^10 = (a*z)^10 := (mul_pow ..).symm
    _ ≤ (v*n)^10 := Nat.pow_le_pow_left scale _
    _ ≤ z*n^10 := by rw [mul_pow];exact Nat.mul_le_mul_right _ small
    _ = (n^9*z)*n := by ring
    _ ≤ (n^9*z)*z^9 := Nat.mul_le_mul_left _ room
    _ = _ := by ring

theorem metrics {n m z k : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (g : List Bool)
    (ok : CoverValidity.valid (CoverBuild.key sets z g)=true) (arity : ∀i,(sets i).card≤k) :
    let D := CoverBuild.data sets hz g
    let E := total z D.sizes
    total z D.quota=n ∧ n≤E ∧ E≤k*m ∧
      total z (width D)≤z*z+Nat.clog 2 (E.choose n) ∧
      (∀p : Fin z,rowSize z (width D) p.val≤(m/z+1)*k) ∧
      ∀q : Fin z,GridScale.colSize z (width D) q.val≤Nat.clog 2 (k*m)*(n/z+1) := by
  intro D E
  obtain ⟨valid,cols⟩ := (CoverValidity.validKey sets hz g).1 ok
  have layout : CoverProjection.Incidences D sets (CoverPool.group hz) := CoverPool.correct sets hz _ _
  have allE : E≤k*m := (sums ..).le.trans (CoverCapacity.totalEdges D layout k arity)
  have totalQ : total z D.quota=n := by
    rw [sums,Finset.sum_comm]
    trans Finset.univ.sum (fun q : Fin z=>(CoverCapacity.fiber D.col q).card)
    · exact Finset.sum_congr rfl (fun q _=>cols q)
    have fibers := Finset.card_eq_sum_card_fiberwise (f:=D.col) (s:=Finset.univ) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)
    simpa only [CoverCapacity.fiber,Finset.card_univ,Fintype.card_fin] using fibers.symm
  have quota : total z D.quota≤E := by
    rw [sums,show E=total z D.sizes from rfl,sums]
    exact Finset.sum_le_sum (fun p _=>Finset.sum_le_sum (fun q _=>valid p q))
  have rows (p : Fin z) : rowSize z (width D) p.val≤(m/z+1)*k := by
    have ru := GridBounds.rowArity z D.sizes D.quota p.val
    rw [rowEq,List.length_map,List.length_range] at ru
    apply ru.trans
    rw [rowSum]
    exact (CoverCapacity.rowEdges D layout p).trans ((Finset.sum_le_sum (g:=fun _=>k) (fun i _=>arity i)).trans
      ((by simp : (CoverCapacity.fiber (CoverPool.group (a:=m) hz) p).sum (fun _=>k)=(CoverCapacity.fiber (CoverPool.group (a:=m) hz) p).card*k).le.trans
        (Nat.mul_le_mul_right _ (CoverCapacity.groupsSmall hz p))))
  have every (p q : Fin z) : D.sizes p.val q.val≤k*m := by
    have part : D.sizes p.val q.val≤rowSize z D.sizes p.val :=
      Finset.single_le_sum (f:=D.sizes p.val) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr q.isLt)
    exact (part.trans (GridScale.rawBounds z D.sizes p).1).trans allE
  refine ⟨totalQ,totalQ ▸ quota,allE,?_,rows,?_⟩
  · change total z (fun p q=>BlockDigits.width (D.sizes p q) (D.quota p q))≤z*z+Nat.clog 2 ((total z D.sizes).choose n)
    exact (GridBounds.size z D.sizes D.quota (fun p hp q hq=>valid ⟨p,hp⟩ ⟨q,hq⟩)).trans_eq
      (congrArg (fun t=>z*z+Nat.clog 2 ((total z D.sizes).choose t)) totalQ)
  · intro q
    have bound := GridBounds.columnArity z D.sizes D.quota q.val (k*m) (fun p hp=>every ⟨p,hp⟩ q)
    rw [column,Segments.length] at bound
    simp only [unitSlots,List.length_map,List.length_range] at bound
    change GridScale.colSize z (width D) q.val≤Nat.clog 2 (k*m)*GridScale.colSize z D.quota q.val at bound
    rw [colSum z q.val D.quota,cols] at bound
    exact bound.trans (Nat.mul_le_mul_left _ (CoverCapacity.groupsSmall hz q))

theorem network {n m z k d P : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (g : List Bool)
    (ok : CoverValidity.valid (CoverBuild.key sets z g)=true) (arity : ∀i,(sets i).card≤k)
    (nz : z≤n) (room : n≤z^9) (d1 : 0<d) (mcap : m≤2*n*d)
    (row : (4*k*d)^10≤z) (col : (4*P)^10≤z) (lg : Nat.clog 2 (k*m)≤2*P) :
    let D := CoverBuild.data sets hz g
    CoverValidity.networkScale (CoverBuild.key sets z g)=GridScale.base n z (width D) := by
  intro D
  obtain ⟨_,_,_,_,rows,cols⟩ := metrics sets hz g ok arity
  rw [CoverValidity.networkScale,CoverBuild.nkey,CoverBuild.zkey,CoverBuild.widths sets hz g]
  apply GridScale.precise
  intro j
  have nbase : n≤GridScale.base n z (width D) := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have grow := Nat.pow_le_pow_left nbase 9
  have rowCap : (m/z+1)*z≤m+z := by rw [Nat.add_mul,Nat.one_mul];exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have colCap : (n/z+1)*z≤n+z := by rw [Nat.add_mul,Nat.one_mul];exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have dn : n≤n*d := Nat.le_mul_of_pos_right _ d1
  have kRow : rowSize z (width D) j.val*z≤(4*k*d)*n := calc
    _ ≤ ((m/z+1)*k)*z := Nat.mul_le_mul_right _ (rows j)
    _ = k*((m/z+1)*z) := by ring
    _ ≤ k*(m+z) := Nat.mul_le_mul_left _ rowCap
    _ ≤ k*(4*(n*d)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by ring
  have kCol : GridScale.colSize z (width D) j.val*z≤(4*P)*n := calc
    _ ≤ (2*P*(n/z+1))*z := Nat.mul_le_mul_right _ ((cols j).trans (Nat.mul_le_mul_right _ lg))
    _ = (2*P)*((n/z+1)*z) := by ring
    _ ≤ (2*P)*(n+z) := Nat.mul_le_mul_left _ colCap
    _ ≤ (2*P)*(n+n) := Nat.mul_le_mul_left _ (Nat.add_le_add_left nz _)
    _ = _ := by ring
  exact ⟨(degree hz room kRow row).trans grow,(degree hz room kCol col).trans grow⟩

end Ssc.CoverGridFigures


