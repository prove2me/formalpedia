-- Prove2me | solution 1 for WeilConjectures.Etale.chartFibre_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:48.699379+00:00
-- url     : https://prove2.me/submissions/11a6e254-b30e-4d6d-ad43-2f22778da455

import Mathlib
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartFibre_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine

/-- The geometric fibre of a chart through an intermediate base change -/
theorem _root_.solution {A C Ω : Type} [CommRing A] [CommRing C] [Field Ω]
    (φ : A →+* C) (ρ' : C →+* Ω) (ρ : A →+* Ω) (hρ : ρ'.comp φ = ρ)
    {X P X' P' : Scheme.{0}} (a : X ⟶ P) [IsOpenImmersion a] (a' : X' ⟶ P') [IsOpenImmersion a']
    {vX : X' ⟶ X} {vP : P' ⟶ P} (hJf : IsPullback vX a' a vP) (pΓ : P ⟶ P1 A) (pΓ' : P' ⟶ P1 C)
    {g' : P1 C ⟶ P1 A} (hvP : IsPullback vP pΓ' pΓ g')
    (hgP : IsPullback g' (P1.π C) (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hPf : IsPullback vP (pΓ' ≫ P1.π C) (pΓ ≫ P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    {v : P1 Ω ⟶ P1 A} (hv : IsPullback v (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    (p' : pullback (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
      Spec.map (CommRingCat.ofHom φ)) ⟶ P1 Ω)
    (hP : IsPullback (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
      Spec.map (CommRingCat.ofHom φ))) p' pΓ v)
    (hp' : p' ≫ P1.π Ω = pullback.snd (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
      Spec.map (CommRingCat.ofHom φ))) :
    ∃ (v' : P1 Ω ⟶ P1 C)
      (iF : pullback (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
        Spec.map (CommRingCat.ofHom φ)) ⟶ P')
      (uF : pullback a (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
        Spec.map (CommRingCat.ofHom φ))) ⟶ X'),
      IsPullback v' (P1.π Ω) (P1.π C) (Spec.map (CommRingCat.ofHom ρ')) ∧
      IsPullback uF (pullback.snd a (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫
        Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)))) a' iF ∧
      IsPullback iF p' pΓ' v' ∧
      iF ≫ vP = pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
        Spec.map (CommRingCat.ofHom φ)) ∧
      iF ≫ pΓ' ≫ P1.π C = pullback.snd (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
        Spec.map (CommRingCat.ofHom φ)) ≫ (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) := by
  have hρs : Spec.map (CommRingCat.ofHom ρ) = Spec.map (CommRingCat.ofHom ρ') ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ]

  have hw1 : v ≫ P1.π A = (P1.π Ω ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [hv.w, hρs, Category.assoc]
  let v' : P1 Ω ⟶ P1 C := hgP.lift v (P1.π Ω ≫ Spec.map (CommRingCat.ofHom ρ')) hw1
  have hv'1 : v' ≫ g' = v := hgP.lift_fst _ _ _
  have hv'2 : v' ≫ P1.π C = P1.π Ω ≫ Spec.map (CommRingCat.ofHom ρ') := hgP.lift_snd _ _ _
  have hv' : IsPullback v' (P1.π Ω) (P1.π C) (Spec.map (CommRingCat.ofHom ρ')) := by
    refine IsPullback.of_right ?_ hv'2 hgP
    rw [hv'1, ← hρs]; exact hv

  have hw2 : pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)) ≫ (pΓ ≫ P1.π A) = (pullback.snd (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)) ≫ (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ'))) ≫
      Spec.map (CommRingCat.ofHom φ) := by
    rw [pullback.condition]; exact (Category.assoc _ _ _).symm
  let iF := hPf.lift (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ))) (pullback.snd (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)) ≫ (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ'))) hw2
  have hfst : iF ≫ vP = pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)) := hPf.lift_fst _ _ _
  have hsnd : iF ≫ pΓ' ≫ P1.π C = pullback.snd (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)) ≫ (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) :=
    hPf.lift_snd _ _ _
  have hcomm : iF ≫ pΓ' = p' ≫ v' := by
    apply hgP.hom_ext
    · rw [Category.assoc iF pΓ' g', ← hvP.w, ← Category.assoc iF vP pΓ, hfst, Category.assoc p' v' g', hv'1, hP.w]
    · rw [Category.assoc iF pΓ' (P1.π C), hsnd, Category.assoc p' v' (P1.π C), hv'2,
        ← Category.assoc p' (P1.π Ω) (Spec.map (CommRingCat.ofHom ρ')), hp']
      exact congrArg _ (Category.id_comp _)
  have hP' : IsPullback iF p' pΓ' v' := by
    refine IsPullback.of_right ?_ hcomm hvP
    rw [hfst, hv'1]; exact hP

  have hw3 : pullback.fst a (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ))) ≫ a = (pullback.snd a (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ))) ≫ iF) ≫ vP := by
    rw [pullback.condition, Category.assoc (pullback.snd a (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)))) iF vP, hfst]
  let uF := hJf.lift (pullback.fst a (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)))) (pullback.snd a (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ))) ≫ iF) hw3
  have hu1 : uF ≫ vX = pullback.fst a (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ))) := hJf.lift_fst _ _ _
  have hu2 : uF ≫ a' = pullback.snd a (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ))) ≫ iF := hJf.lift_snd _ _ _
  have hJ' : IsPullback uF (pullback.snd a (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)))) a' iF := by
    refine IsPullback.of_right ?_ hu2 hJf
    rw [hu1, hfst]; exact IsPullback.of_hasPullback a (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)))
  exact ⟨v', iF, uF, hv', hJ', hP', hfst, hsnd⟩
end

end
