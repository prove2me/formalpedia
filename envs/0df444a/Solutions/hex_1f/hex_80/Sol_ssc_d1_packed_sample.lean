-- Prove2me | solution 1 for ssc_d1_packed_sample
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:16.985467+00:00
-- url     : https://prove2.me/submissions/285042ca-c8cf-48a0-be9f-59ae2828a1d6

import Definitions.hex_59.hex_ee.Def_SscPackedSample
import Theorems.hex_38.hex_6f.Thm_ssc_d1_grouped_sample
import Theorems.hex_54.hex_5d.Thm_ssc_d1_packed_row_split
import Theorems.hex_83.hex_3e.Thm_ssc_d1_tile_mode_index
private theorem readColumn {R : Type} [CommRing R] {n r : ℕ} (rows cols : Fin n → Fin r)
    (x y : Fin n → Bool) (g : Fin r) (j : Fin n) (belongs : cols j=g) :
    Ssc.D1.columnValue (R:=R) rows cols g (Ssc.D1.packAssignment rows cols (x,y) g) j=(if x j then 1 else 0) := by
  have split := (Ssc.D1.groupBits rows cols g).apply_symm_apply (Ssc.D1.readGroups rows y g,Ssc.D1.readGroups cols x g)
  unfold Ssc.D1.columnValue
  rw [show Ssc.D1.groupBits rows cols g (Ssc.D1.packAssignment rows cols (x,y) g)=_ from split,
    Ssc.D1.localBits,dif_pos belongs]
  change (if x ((Ssc.D1.portNumber cols g ((Ssc.D1.portNumber cols g).symm ⟨j,belongs⟩)).val) then 1 else 0)=_
  rw [Equiv.apply_symm_apply]

theorem solution {R K : Type} [CommRing R] [Fintype K] [DecidableEq K] {n a r l h : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (injective : Function.Injective L.place)
    (hom : Ssc.D1.dyadicIntegers →+* R) (shift : Ssc.D1.Grid a) (active : shift≠0)
    (level : Ssc.D1.gridLevel shift=L.coord.val) (p : ℕ) (positive : 0<p) (z : R) (precision : (2:R)^p=0)
    (lv : Fin l → Fin r) (rv : Fin h → Fin r) (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n))
    (le : Fin l → List Bool → R) (re : Fin h → List Bool → R)
    (leftPorts : ∀ v, ∀ e∈lp v, L.rowSide e=lv v) (rightPorts : ∀ v, ∀ e∈rp v, L.colSide e=rv v) :
    let W := Ssc.D1.portWeight hom L.place shift z
    let retained := Ssc.D1.retainedEntry L.rowSide L.colSide lv rv lp rp le re
    ∃ Q : Fin n → L.Addresses → ℕ → R,
      (∀ e t, (L.place e).1≠t.1 ∨ L.rowSide e≠(L.endpoints t).1 ∨ L.rowSide e=(L.endpoints t).2 → ∀ b, Q e t b=0) ∧
      Ssc.D1.deformation (Ssc.D1.vertexProduct lp le) (Ssc.D1.vertexProduct rp re) W =
        L.childSum p W Q retained := by
  classical
  let W := Ssc.D1.portWeight hom L.place shift z
  have higher : (2:R)^(p+1)=0 := by simp [pow_succ,precision]
  choose Q support decompose using
    (fun e => ssc_d1_packed_row_split hom L.place injective L.symbols shift active L.coord level p z higher e)
  refine ⟨Q,support,?_⟩
  apply ssc_d1_grouped_sample L.rowSide L.colSide lv rv lp rp le re leftPorts rightPorts W
    (L.localTerm W) (L.coefficients (p:=p) Q) (L.sources p) (fun g h j => L.tier g h j) (L.order p) p positive precision
  intro x y g i
  let e := Ssc.D1.groupedPosition L.rowSide ⟨g,i⟩
  let X : Fin n → R := fun j => if x j then 1 else 0
  let assignment := Ssc.D1.packAssignment L.rowSide L.colSide (x,y)
  have own : L.rowSide e=g := (Ssc.D1.portNumber L.rowSide g i).property
  have parts := decompose e X
  change ∑ j, W e j*X j =
    (∑ j, if L.rowSide e=L.colSide j then W e j*X j else 0) +
    ∑ t, (Finset.range p).sum (fun b => Q e t b*((2:R)^(b+1)*Ssc.D1.tileMoment L.place L.coord.val t b X)) at parts
  rw [parts]
  congr 1
  · unfold Ssc.D1.TileLayout.localTerm
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : L.colSide j=g
    · simp only [own,h,if_true]
      rw [readColumn _ _ x y g j h]
    · simp only [own,Ne.symm h,h,if_false]
  · let term := fun v : L.Addresses × Fin p => Q e v.1 v.2.val*((2:R)^(v.2.val+1)*Ssc.D1.tileMoment L.place L.coord.val v.1 v.2.val X)
    have onlyHere (v) (diff : (L.modeEnds p v).1≠g) : term v=0 := by
      have h : L.rowSide e≠(L.endpoints v.1).1 := fun eq => diff (eq.symm.trans own)
      simp [term,support e v.1 (Or.inr (Or.inl h))]
    have index := ssc_d1_tile_mode_index (R:=R) (L.modeEnds p)
    calc
      _ = ∑ v : L.Addresses × Fin p, term v := by
        conv_rhs => rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro t _
        exact (Fin.sum_univ_eq_sum_range _ p).symm
      _ = ∑ v : Ssc.D1.Incoming (L.counts p) g, term (Ssc.D1.modeAddress (L.modeEnds p) ⟨g,v⟩) :=
        index.2 g term onlyHere
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        let mode := L.address g v.1 v.2
        have src : (L.endpoints mode.1).2=v.1 := congrArg Prod.snd (index.1 g v)
        change Q e mode.1 mode.2.val*((2:R)^(mode.2.val+1)*Ssc.D1.tileMoment L.place L.coord.val mode.1 mode.2.val X) =
          Q e mode.1 mode.2.val*((2:R)^(mode.2.val+1)*Ssc.D1.tileMoment L.place L.coord.val mode.1 mode.2.val
            (Ssc.D1.columnValue L.rowSide L.colSide v.1 (assignment v.1)))
        congr 2
        apply Finset.sum_congr rfl
        intro j hj
        have hit : Ssc.D1.tileAt L.place L.coord.val j=mode.1 := (Finset.mem_filter.mp hj).2
        have h : L.colSide j=v.1 := (congrArg (fun t => (L.endpoints t).2) hit).trans src
        rw [show Ssc.D1.columnValue L.rowSide L.colSide v.1 (assignment v.1) j=(X j:R) from readColumn _ _ x y v.1 j h]
