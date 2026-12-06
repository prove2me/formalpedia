-- Prove2me | solution 1 for ssc_d1_sample_from_rows
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:54.975813+00:00
-- url     : https://prove2.me/submissions/bf452dc9-dab3-45a0-b270-43cc1c9dabd7

import Definitions.hex_b1.hex_0d.Def_SscRecursion
import Theorems.hex_38.hex_6f.Thm_ssc_d1_grouped_sample
import Theorems.hex_83.hex_3e.Thm_ssc_d1_tile_mode_index
import Theorems.hex_83.hex_40.Thm_ssc_d1_network_sum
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
    (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R) (p : ℕ)
    (positive : 0<p) (precision : (2:R)^p=0) (expands : L.RowExpansion p W Q)
    (off : ∀ e j, (L.place e).1≠(L.place j).1 → W e j=0)
    (lv : Fin l → Fin r) (rv : Fin h → Fin r) (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n))
    (le : Fin l → List Bool → R) (re : Fin h → List Bool → R)
    (leftPorts : ∀ v, ∀ e∈lp v, L.rowSide e=lv v) (rightPorts : ∀ v, ∀ e∈rp v, L.colSide e=rv v) :
    Ssc.D1.deformation (Ssc.D1.vertexProduct lp le) (Ssc.D1.vertexProduct rp re) W =
      L.networkSum p W Q lv rv lp rp leftPorts rightPorts le re := by
  classical
  obtain ⟨support,decompose⟩ := expands
  rw [←ssc_d1_network_sum L injective p W Q off (fun e t diff => support e t (Or.inl diff)) lv rv lp rp leftPorts rightPorts le re]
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
