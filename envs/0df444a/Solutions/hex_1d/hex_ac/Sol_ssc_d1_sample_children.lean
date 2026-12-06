-- Prove2me | solution 1 for ssc_d1_sample_children
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:51.163365+00:00
-- url     : https://prove2.me/submissions/a7c2ed6d-bdc3-4821-b982-9201fe26e84f

import Definitions.hex_8a.hex_a8.Def_SscGroupedDeformation
import Theorems.hex_fa.hex_7a.Thm_ssc_d1_visit_children


theorem solution {R : Type} [CommRing R] {n r modes : ℕ} {b : Fin r → ℕ} {m : Fin r → Fin r → ℕ}
    (A B : (Fin n → Bool) → R) (W : Fin n → Fin n → R)
    (rows : Fin r → ℕ) (position : (Σ g, Fin (rows g)) ≃ Fin n)
    (assignment : ((Fin n → Bool) × (Fin n → Bool)) ≃ (∀ g, Fin (b g)))
    (entry : ∀ g, Fin (b g) → R) (readBit : ∀ g, Fin (rows g) → Fin (b g) → Bool)
    (localValue : ∀ g, Fin (rows g) → Fin (b g) → R)
    (coefficient : ∀ g, Fin (rows g) → Ssc.D1.Incoming m g → R)
    (source : Ssc.D1.SourceForms (R:=R) b m)
    (tier : ∀ t s, Fin (m t s) → ℕ) (order : Fin modes ≃ Σ t, Ssc.D1.Incoming m t)
    (p : ℕ) (hp : 0<p) (precision : (2:R)^p=0)
    (retained : ∀ x y, A y*B x=∏ g, entry g (assignment (x,y) g))
    (readout : ∀ x y g h, y (position ⟨g,h⟩)=readBit g h (assignment (x,y) g))
    (rowValue : ∀ x y g h, (∑ j, W (position ⟨g,h⟩) j * (if x j then 1 else 0)) =
      localValue g h (assignment (x,y) g) +
      ∑ z : Ssc.D1.Incoming m g, coefficient g h z *
        ((2:R)^(tier g z.1 z.2+1)*source g z.1 z.2 (assignment (x,y) z.1))) :
    let P := Ssc.D1.groupedRows rows entry readBit localValue coefficient
    Ssc.D1.deformation A B W = Ssc.D1.visitExponents (fun acc xs =>
      let code := Ssc.D1.readModeWord p order xs
      acc + (2:R)^(Ssc.D1.codeWeight (fun t s z => tier t s z+1) code) *
        Finset.univ.prod (Ssc.D1.codedChild P source code))
      (List.ofFn (fun i => tier (order i).1 (order i).2.1 (order i).2.2)) (p-1) [] 0 := by
  classical
  let P := Ssc.D1.groupedRows rows entry readBit localValue coefficient
  dsimp only
  refine Eq.trans ?_ (ssc_d1_visit_children P source tier order p hp precision)
  let S := fun (xy : (Fin n → Bool) × (Fin n → Bool)) => A xy.2 * B xy.1 *
    ∏ i, Ssc.D1.selector (xy.2 i) (∑ j, W i j*(if xy.1 j then 1 else 0))
  have flatten : Ssc.D1.deformation A B W = ∑ xy, S xy := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [flatten]
  apply Fintype.sum_equiv assignment
  rintro ⟨x,y⟩
  dsimp only [S,Ssc.D1.groupsValue]
  rw [retained]
  change (∏ g, entry g (assignment (x,y) g)) * _ =
    ∏ t, MvPolynomial.eval _ (P t (assignment (x,y) t))
  have evalRow (g : Fin r) (h : Fin (rows g)) :
      Ssc.D1.selector (y (position ⟨g,h⟩)) (∑ j, W (position ⟨g,h⟩) j*(if x j then 1 else 0)) =
      MvPolynomial.eval (fun z : Ssc.D1.Incoming m g =>
        (2:R)^(tier g z.1 z.2+1)*source g z.1 z.2 (assignment (x,y) z.1))
        (Ssc.D1.selector (readBit g h (assignment (x,y) g))
          (MvPolynomial.C (localValue g h (assignment (x,y) g))+
            ∑ z, MvPolynomial.C (coefficient g h z)*MvPolynomial.X z)) := by
    rw [readout x y g h,rowValue x y g h]
    cases readBit g h (assignment (x,y) g) <;> simp [Ssc.D1.selector]
  have split :
      (∏ i, Ssc.D1.selector (y i) (∑ j, W i j*(if x j then 1 else 0))) =
      ∏ g, ∏ h, Ssc.D1.selector (y (position ⟨g,h⟩))
        (∑ j, W (position ⟨g,h⟩) j*(if x j then 1 else 0)) := by
    let term := fun i : Fin n => Ssc.D1.selector (y i) (∑ j, W i j*(if x j then 1 else 0))
    calc
      _ = ∏ z : Σ g, Fin (rows g), term (position z) :=
        Fintype.prod_equiv position.symm _ _ (by simp [term])
      _ = _ := Fintype.prod_sigma (fun z => term (position z))
  rw [split,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  dsimp only [P,Ssc.D1.groupedRows]
  rw [map_mul,MvPolynomial.eval_C,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro h _
  exact evalRow g h
