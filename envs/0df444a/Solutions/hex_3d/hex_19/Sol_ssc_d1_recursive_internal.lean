-- Prove2me | solution 1 for ssc_d1_recursive_internal
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:57.500872+00:00
-- url     : https://prove2.me/submissions/5419a6b6-3f30-4ab3-af8d-32e43c96fa42

import Theorems.hex_2f.hex_2d.Thm_ssc_d1_recursive_sample
import Theorems.hex_18.hex_a2.Thm_ssc_d1_matrix_recovery
import Theorems.hex_3f.hex_a6.Thm_ssc_d1_packed_kernel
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

private theorem coordinate_fill {R : Type} [CommRing R] {g : Polynomial R} (mon : g.Monic)
    (c : ℕ → R) (i : ℕ) (hi : i<g.natDegree) :
    ((AdjoinRoot.modByMonicHom mon) (Ssc.D1.fromCoordinates mon c)).coeff i=c i := by
  let k : Fin g.natDegree := ⟨i,hi⟩
  change (AdjoinRoot.powerBasisAux' mon).repr ((AdjoinRoot.powerBasisAux' mon).repr.symm _) k=_
  rw [LinearEquiv.apply_symm_apply]
  rfl
  
private theorem assemble {R : Type} [CommRing R] {f : Polynomial R} (mon : f.Monic) (ell : ℕ)
    (c : ℕ → ℕ → R) (x : Ssc.D1.CoefficientTower f ell) (hc : ∀ j i, c j i=Ssc.D1.towerCoordinate mon ell x j i) :
    Ssc.D1.coordinateValue mon ell c=x := by
  apply (AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow ell)).repr.injective
  ext j
  apply (AdjoinRoot.powerBasisAux' mon).repr.injective
  ext i
  change Ssc.D1.towerCoordinate mon ell (Ssc.D1.coordinateValue mon ell c) j i=Ssc.D1.towerCoordinate mon ell x j i
  unfold Ssc.D1.towerCoordinate Ssc.D1.coordinateValue
  rw [coordinate_fill (Polynomial.monic_X_pow ell) _ j j.isLt,coordinate_fill mon _ i i.isLt]
  exact hc j i

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (degree : 0<f.natDegree) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (ell p : ℕ) (hell : 0<ell) (hp : 0<p) (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f ell)) (P : Ssc.D1.CallPlacement G)
    (enough : G.edges*(2*2^P.a-1)<2^f.natDegree)
    (child : ∀ H : Ssc.D1.PortNetwork (Ssc.D1.integralTower f ell), H.edges<G.edges → (v : ℕ) → Ssc.D1.modularTower f ell v)
    (correct : ∀ H smaller v, child H smaller v=Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f ell H.value) :
    P.recover mon p child=Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f ell G.value := by
  classical
  let words : Finset (Fin f.natDegree → Bool) := Finset.univ
  have card : G.edges*(2*2^P.a-1)<words.card := by simpa [words,Fintype.card_fun] using enough
  let A := Ssc.D1.vertexProduct G.leftPort G.leftEntry
  let B := Ssc.D1.vertexProduct G.rightPort G.rightEntry
  let base := Ssc.D1.packetCenter P.a
  let slots := Ssc.D1.packedPort P.place
  let val := Ssc.D1.sampleValue P.u p ell f base slots A B
  unfold Ssc.D1.CallPlacement.recover
  apply assemble
  intro j i
  have expected := ssc_d1_matrix_recovery degree P.u p ell P.positive P.width hp hell f mon rfl irr
    base slots (ssc_d1_packed_kernel P.place P.injective).2.2 A B words card j i
  refine Eq.trans (useActive P.u G.edges p _ _ _ ?_) expected
  intro t act
  have atPoint : P.sample mon p child t=val t := funext (fun z =>
    ssc_d1_recursive_sample mon degree ell p hp G P child correct t act z)
  unfold Ssc.D1.readJetResidues
  simp only [atPoint,val,A,B,base,slots,words]
