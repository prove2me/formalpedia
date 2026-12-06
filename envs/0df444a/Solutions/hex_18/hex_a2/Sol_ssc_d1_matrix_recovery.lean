-- Prove2me | solution 1 for ssc_d1_matrix_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:16.973573+00:00
-- url     : https://prove2.me/submissions/9770c989-5452-4a44-b3d3-c460a2ec7f9d

import Definitions.hex_86.hex_3d.Def_SscSampleValue
import Theorems.hex_37.hex_0f.Thm_ssc_d1_call_interpolation
import Theorems.hex_3e.hex_6c.Thm_ssc_d1_call_coordinate
import Theorems.hex_34.hex_5e.Thm_ssc_d1_centered_kernel
private theorem portSpec {a : ℕ} (b t : Ssc.D1.Grid a) (r : Option (Ssc.D1.Grid a)) :
    (Ssc.D1.integralPortShift b t r).map Ssc.D1.dyadicIntegers.subtype = Ssc.D1.scalarPortShift b t r := by
  classical
  have existsP : ∃ P : Polynomial Ssc.D1.dyadicIntegers, P.map Ssc.D1.dyadicIntegers.subtype = Ssc.D1.scalarPortShift b t r := by
    cases r with
    | none => exact ⟨0,by simp [Ssc.D1.scalarPortShift]⟩
    | some q => exact (ssc_d1_centered_kernel b q t).2.2.2
  dsimp [Ssc.D1.integralPortShift]
  rw [dif_pos existsP]
  exact existsP.choose_spec
private theorem deformMap {R T : Type} [CommRing R] [CommRing T] {n : ℕ} (φ : R →+* T)
    (A B : (Fin n → Bool) → R) (W : Fin n → Fin n → R) :
    φ (Ssc.D1.deformation A B W) = Ssc.D1.deformation (φ ∘ A) (φ ∘ B) (fun i j => φ (W i j)) := by
  simp [Ssc.D1.deformation,Ssc.D1.selector,apply_ite φ]

theorem solution {a M e : ℕ} (he : 0<e) (u p ell : ℕ) (hu : 0<u) (uM : u≤M) (hp : 0<p) (hell : 0<ell)
    (f : Polynomial ℤ) (mon : f.Monic) (degree : f.natDegree=e) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (b : Ssc.D1.Grid a) (slot : Fin M → Fin M → Option (Ssc.D1.Grid a))
    (diag : ∀ i j, slot i j=some b ↔ i=j) (left right : (Fin M → Bool) → Ssc.D1.integralTower f ell)
    (words : Finset (Fin e → Bool)) (enough : M*(2*2^a-1)<words.card) (j i : ℕ) :
    Ssc.D1.recoverResidues u M p (Ssc.D1.centeredGridRep b)
      (Ssc.D1.readJetResidues u M p ell mon (fun t =>
        Ssc.D1.sampleInterpolant words f ell (Ssc.D1.nodePrecision u M p t)
          (Ssc.D1.sampleValue u p ell f b slot left right t)) j i) =
      Ssc.D1.towerCoordinate (mon.map _) ell
        (Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f ell (Finset.univ.sum (fun x => left x*right x))) j i := by
  classical
  let K := Ssc.D1.integralTower f ell
  let Q := Ssc.D1.rationalTower f ell
  let toQ := Ssc.D1.towerTransfer Ssc.D1.dyadicIntegers.subtype f ell
  have transfer := ssc_d1_call_coordinate Ssc.D1.dyadicIntegers.subtype f mon ell
  have injective : Function.Injective toQ := transfer.2.1 Subtype.coe_injective
  obtain ⟨jets,given,recover⟩ := ssc_d1_call_interpolation he u p ell hu uM hp hell f mon degree irr b slot diag left right words enough
  apply recover
  intro t _ w _
  let v := Ssc.D1.nodePrecision u M p t
  let reduce := Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f ell
  let inc := algebraMap Ssc.D1.dyadicIntegers K
  let weight := fun i j => (Ssc.D1.integralPortShift b t (slot i j)).map inc
  let G := Ssc.D1.deformation (fun x => Polynomial.C (left x)) (fun x => Polynomial.C (right x)) weight
  have port (i j) : (weight i j).map toQ = (Ssc.D1.portKernel (K:=Q) b (slot i j)).comp
        ((Ssc.D1.shiftAt b t).map (algebraMap ℚ Q)) := by
    dsimp only [weight]
    rw [Polynomial.map_map,show toQ.comp inc=_ from transfer.2.2,←Polynomial.map_map,portSpec]
    cases slot i j with
    | none => simp [Ssc.D1.scalarPortShift,Ssc.D1.portKernel]
    | some q => exact Polynomial.map_comp ..
  have eq : jets t=G := by
    apply Polynomial.map_injective toQ injective
    rw [(given t)]
    change (Polynomial.compRingHom ((Ssc.D1.shiftAt b t).map (algebraMap ℚ Q)))
      (Ssc.D1.deformation _ _ _) = (Polynomial.mapRingHom toQ) (Ssc.D1.deformation _ _ weight)
    rw [deformMap,deformMap]
    simp only [Function.comp_def,Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.coe_compRingHom,
      Polynomial.C_comp,port]
    rfl
  rw [eq]
  let z := Ssc.D1.samplePoint f ell v w
  dsimp only
  rw [Polynomial.eval_map]
  change Ssc.D1.sampleValue u p ell f b slot left right t z = (Polynomial.eval₂RingHom reduce z) G
  dsimp only [G]
  rw [deformMap]
  have comm := (ssc_d1_call_coordinate (Ssc.D1.residueHom v) f mon ell).2.2
  have localEval (i j) : (Polynomial.eval₂RingHom reduce z) (weight i j) =
      (Ssc.D1.integralPortShift b t (slot i j)).eval₂
        ((algebraMap (ZMod (2^v)) (Ssc.D1.modularTower f ell v)).comp (Ssc.D1.residueHom v)) z := by
    change ((Ssc.D1.integralPortShift b t (slot i j)).map inc).eval₂ reduce z=_
    rw [Polynomial.eval₂_map,show reduce.comp inc=_ from comm]
  simp only [Ssc.D1.sampleValue,Function.comp_def,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,localEval]
  rfl
