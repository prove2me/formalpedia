-- Prove2me | solution 1 for ssc_d1_packed_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:54.933921+00:00
-- url     : https://prove2.me/submissions/3f892a68-79de-4597-9115-ebf449771e7f

import Definitions.hex_5c.hex_c1.Def_SscPackedRecovery
import Theorems.hex_18.hex_a2.Thm_ssc_d1_matrix_recovery
import Theorems.hex_3f.hex_a6.Thm_ssc_d1_packed_kernel
import Theorems.hex_1f.hex_80.Thm_ssc_d1_packed_sample
private theorem useActive {a : ℕ} (u M p : ℕ) (rep : Ssc.D1.Grid a → ℤ)
    (x y : ∀ t, ℕ → ZMod (2^Ssc.D1.nodePrecision u M p t))
    (same : ∀ t, Ssc.D1.activeShift u t → x t=y t) :
    Ssc.D1.recoverResidues u M p rep x=Ssc.D1.recoverResidues u M p rep y := by
  unfold Ssc.D1.recoverResidues Ssc.D1.recoverLocalJets Ssc.D1.combineJets
  apply congrArg (Ssc.D1.rationalResidue p)
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨nz,pos⟩ := Finset.mem_filter.mp ht
  have act : Ssc.D1.activeShift u t := ⟨(Finset.mem_erase.mp nz).1,by
    by_contra! h
    have eq : u-Ssc.D1.gridLevel t=0 := Nat.sub_eq_zero_of_le h
    simp [eq] at pos⟩
  simp only [same t act]

theorem solution {K : Type} [Fintype K] [DecidableEq K] {a M e r l h : ℕ}
    (he : 0<e) (u p ell : ℕ) (hu : 0<u) (uM : u≤M) (ua : u≤a) (hp : 0<p) (hell : 0<ell)
    (f : Polynomial ℤ) (mon : f.Monic) (degree : f.natDegree=e) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (place : Fin M → K × Fin (2^a)) (inj : Function.Injective place) (symbols : Fin a → K → Fin r × Fin r)
    (lv : Fin a → Fin l → Fin r) (rv : Fin a → Fin h → Fin r)
    (lp : Fin l → List (Fin M)) (rp : Fin h → List (Fin M))
    (le : Fin l → List Bool → Ssc.D1.integralTower f ell) (re : Fin h → List Bool → Ssc.D1.integralTower f ell)
    (rowPorts : ∀ (i : Fin a) v, ∀ j∈lp v, (Ssc.D1.tileGroups (symbols i) (Ssc.D1.tileAt place i.val j)).1=lv i v)
    (colPorts : ∀ (i : Fin a) v, ∀ j∈rp v, (Ssc.D1.tileGroups (symbols i) (Ssc.D1.tileAt place i.val j)).2=rv i v)
    (words : Finset (Fin e → Bool)) (enough : M*(2*2^a-1)<words.card) :
    let v : Ssc.D1.Grid a → ℕ := Ssc.D1.nodePrecision u M p
    ∃ samples : ∀ t : Ssc.D1.Grid a, Ssc.D1.modularTower f ell (v t) → Ssc.D1.modularTower f ell (v t),
      (∀ t, ¬Ssc.D1.activeShift u t → ∀ z, samples t z=0) ∧
      (∀ t (act : Ssc.D1.activeShift u t) z,
        let L := Ssc.D1.nodeLayout place symbols ua t act
        let W := Ssc.D1.portWeight (Ssc.D1.scalarToSample f ell (v t)) place t z
        let reduce := Ssc.D1.towerTransfer (Ssc.D1.residueHom (v t)) f ell
        let retained := Ssc.D1.retainedEntry L.rowSide L.colSide (lv L.coord) (rv L.coord) lp rp
          (Ssc.D1.reduceEntry reduce le) (Ssc.D1.reduceEntry reduce re)
        ∃ Q : Fin M → L.Addresses → ℕ → Ssc.D1.modularTower f ell (v t),
          (∀ i T, (place i).1≠T.1 ∨ L.rowSide i≠(L.endpoints T).1 ∨ L.rowSide i=(L.endpoints T).2 → ∀ b, Q i T b=0) ∧
          samples t z=L.childSum (v t) W Q retained) ∧
      ∀ j i, Ssc.D1.recoverResidues u M p (Ssc.D1.centeredGridRep (Ssc.D1.packetCenter a))
        (Ssc.D1.readJetResidues u M p ell mon (fun t => Ssc.D1.sampleInterpolant words f ell (v t) (samples t)) j i) =
        Ssc.D1.towerCoordinate (mon.map _) ell (Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f ell
          (Finset.univ.sum (fun x => Ssc.D1.vertexProduct lp le x*Ssc.D1.vertexProduct rp re x))) j i := by
  classical
  let v : Ssc.D1.Grid a → ℕ := Ssc.D1.nodePrecision u M p
  let base := Ssc.D1.packetCenter a
  let slots := Ssc.D1.packedPort place
  let A := Ssc.D1.vertexProduct lp le
  let B := Ssc.D1.vertexProduct rp re
  let values := Ssc.D1.sampleValue u p ell f base slots A B
  let samples := fun t (z : Ssc.D1.modularTower f ell (v t)) => if Ssc.D1.activeShift u t then values t z else 0
  refine ⟨samples,fun t ht z => if_neg ht,?_,?_⟩
  · intro t act z
    let L := Ssc.D1.nodeLayout place symbols ua t act
    let T := Ssc.D1.modularTower f ell (v t)
    let φ := Ssc.D1.towerTransfer (Ssc.D1.residueHom (v t)) f ell
    have positive : 0<v t := by dsimp [v,Ssc.D1.nodePrecision]; omega
    have size : (2:ZMod (2^(v t)))^(v t)=0 := by exact_mod_cast ZMod.natCast_self (2^(v t))
    have zero : (2:T)^(v t)=0 := by
      simpa only [map_pow,map_ofNat,map_zero] using congrArg (algebraMap (ZMod (2^(v t))) T) size
    obtain ⟨Q,support,property⟩ := ssc_d1_packed_sample L inj (Ssc.D1.scalarToSample f ell (v t)) t act.1 rfl
      (v t) positive z zero (lv L.coord) (rv L.coord) lp rp (Ssc.D1.reduceEntry φ le) (Ssc.D1.reduceEntry φ re)
      (rowPorts L.coord) (colPorts L.coord)
    refine ⟨Q,support,?_⟩
    rw [show samples t z=values t z from if_pos act]
    have left : φ ∘ A=Ssc.D1.vertexProduct lp (Ssc.D1.reduceEntry φ le) := by
      funext x
      simp [A,Ssc.D1.vertexProduct,Ssc.D1.reduceEntry]
    have right : φ ∘ B=Ssc.D1.vertexProduct rp (Ssc.D1.reduceEntry φ re) := by
      funext x
      simp [B,Ssc.D1.vertexProduct,Ssc.D1.reduceEntry]
    change Ssc.D1.deformation (φ ∘ A) (φ ∘ B) (Ssc.D1.portWeight (Ssc.D1.scalarToSample f ell (v t)) place t z)=_
    rw [left,right]
    exact property
  · intro j i
    have original := ssc_d1_matrix_recovery he u p ell hu uM hp hell f mon degree irr base slots
      (ssc_d1_packed_kernel place inj).2.2 A B words enough j i
    refine Eq.trans (useActive u M p _ _ _ ?_) original
    intro t ht
    have eq : samples t=values t := funext (fun z => if_pos ht)
    unfold Ssc.D1.readJetResidues
    simp only [eq,values]
