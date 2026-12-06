-- Prove2me | solution 1 for ssc_d1_call_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:42.752843+00:00
-- url     : https://prove2.me/submissions/9e510969-ab31-4ad0-81d4-7026ca164969

import Definitions.hex_f0.hex_38.Def_SscCallRecovery
import Theorems.hex_86.hex_13.Thm_ssc_d1_call_reconstruction
import Theorems.hex_8e.hex_1c.Thm_ssc_d1_extension_interpolation
private theorem proper {R : Type} [CommRing R] [Nontrivial R]
    (f : Polynomial R) (mon : f.Monic) (pos : 0<f.natDegree) : Nontrivial (AdjoinRoot f) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro top
  have unit := Ideal.span_singleton_eq_top.mp top
  simp [mon.eq_one_of_isUnit unit] at pos

private theorem interpolate {e : ℕ} (he : 0<e) (f : Polynomial ℤ) (mon : f.Monic) (deg : f.natDegree=e)
    (irr : Irreducible (f.map (Int.castRingHom (ZMod 2)))) (ell bits : ℕ) (hell : 0<ell)
    (hp : 0<bits) (words : Finset (Fin e → Bool)) (P : Polynomial (Ssc.D1.modularTower f ell bits))
    (values : Ssc.D1.modularTower f ell bits → Ssc.D1.modularTower f ell bits)
    (bound : P.natDegree<words.card) (valuesAt : ∀ w ∈ words, let z:=Ssc.D1.samplePoint f ell bits w
      values z=P.eval z) : Ssc.D1.sampleInterpolant words f ell bits values=P := by
  classical
  cases bits with
  | zero => omega
  | succ p =>
    let _ : Fact (1<2^(p+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)⟩
    let g := Ssc.D1.integralModulus f (Ssc.D1.Scalars p)
    have dg : g.natDegree=e := (Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _
      (mon.leadingCoeff ▸ isUnit_one)).trans deg
    let _ := proper g (mon.map _) (dg ▸ he)
    let _ := proper ((Polynomial.X : Polynomial (AdjoinRoot g))^ell) (Polynomial.monic_X_pow _) (by simpa using hell)
    have eq : g.map (Ssc.D1.reduction p)=f.map (Int.castRingHom (ZMod 2)) := by ext i; simp [g,Ssc.D1.integralModulus]
    have d2 : (g.map (Ssc.D1.reduction p)).natDegree=e := eq ▸
      (Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ (mon.leadingCoeff ▸ isUnit_one)).trans deg
    exact ssc_d1_extension_interpolation he p g (eq ▸ irr) d2
      (AdjoinRoot.of (Polynomial.X^ell)) words P values bound valuesAt

theorem solution {a M e : ℕ} (he : 0<e) (u p ell : ℕ) (hu : 0<u) (uM : u≤M) (hp : 0<p) (hell : 0<ell)
    (f : Polynomial ℤ) (mon : f.Monic) (degree : f.natDegree=e)
    (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (b : Ssc.D1.Grid a) (slot : Fin M → Fin M → Option (Ssc.D1.Grid a))
    (diag : ∀ i j, slot i j=some b ↔ i=j) (left right : (Fin M → Bool) → Ssc.D1.integralTower f ell)
    (words : Finset (Fin e → Bool)) (enough : M*(2*2^a-1)<words.card) :
    let toQ := Ssc.D1.towerTransfer Ssc.D1.dyadicIntegers.subtype f ell
    let toMod := fun v => Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f ell
    let F := Ssc.D1.callPolynomial b slot (toQ ∘ left) (toQ ∘ right)
    let precision := Ssc.D1.nodePrecision u M p
    let active := (Finset.univ.erase 0).filter (fun t : Ssc.D1.Grid a => 0 < (3*M+u-1)/u*(u-Ssc.D1.gridLevel t))
    ∃ localJets : Ssc.D1.Grid a → Polynomial (Ssc.D1.integralTower f ell),
      (∀ t, (localJets t).map toQ=F.comp ((Polynomial.C (Ssc.D1.centeredGridRep b t:ℚ) +
        Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X).map (algebraMap ℚ _))) ∧
      ∀ values : ∀ t, Ssc.D1.modularTower f ell (precision t) → Ssc.D1.modularTower f ell (precision t),
      (∀ t ∈ active, ∀ w ∈ words, let z:=Ssc.D1.samplePoint f ell (precision t) w
        values t z = ((localJets t).map (toMod (precision t))).eval z) →
      ∀ j i, Ssc.D1.recoverResidues u M p (Ssc.D1.centeredGridRep b)
        (Ssc.D1.readJetResidues u M p ell mon
          (fun t => Ssc.D1.sampleInterpolant words f ell (precision t) (values t)) j i) =
        Ssc.D1.towerCoordinate (mon.map _) ell
          (toMod p (Finset.univ.sum (fun x => left x*right x))) j i := by
  classical
  obtain ⟨jets,correct,recover⟩ := ssc_d1_call_reconstruction u p ell hu uM f mon b slot diag left right
  dsimp only
  refine ⟨jets,fun t => (correct t).2,?_⟩
  intro values matchAt j i
  apply recover
  intro t ht
  apply interpolate he f mon degree irr ell _ hell
  · unfold Ssc.D1.nodePrecision
    omega
  · exact (Polynomial.natDegree_map_le ..).trans_lt ((correct t).1.trans_lt enough)
  · exact matchAt t ht
