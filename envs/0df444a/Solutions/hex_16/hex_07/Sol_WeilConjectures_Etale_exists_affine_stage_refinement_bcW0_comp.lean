-- Prove2me | solution 1 for WeilConjectures.Etale.exists_affine_stage_refinement_bcW0_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:54:00.903433+00:00
-- url     : https://prove2.me/submissions/a7f6d423-fcf7-4d84-88b1-4173d4d582a8

import Mathlib
import Theorems.hex_95.hex_02.Thm_WeilConjectures_Etale_bc_stage_squares
import Theorems.hex_74.hex_d6.Thm_WeilConjectures_Etale_exists_stage_etale_nbhd
import Theorems.hex_b8.hex_f0.Thm_WeilConjectures_Etale_isPullback_iterated
import Theorems.hex_8e.hex_e7.Thm_WeilConjectures_Etale_rsl_stage_facts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_affine_stage_refinement_bcW0_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale

/-- An étale neighbourhood over the strict henselization is refined by one from a stage (with compatibilities) -/
theorem _root_.solution {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) {W₀ : Scheme.{0}} [IsAffine W₀] (j₀ : W₀ ⟶ W) [Etale j₀]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B))
    {U : Scheme.{0}} (j : U ⟶ bcW₀ D e j₀ (algebraMap B (OSh s))) [Etale j] (u : U) :
    let φ := algebraMap B (OSh s)
    ∃ (l : I₀ s) (iP : bcP D φ ⟶ bcP D (RSL.phi s l))
      (iW : bcW D e φ ⟶ bcW D e (RSL.phi s l))
      (iW₀ : bcW₀ D e j₀ φ ⟶ bcW₀ D e j₀ (RSL.phi s l)),
      IsPullback iP (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ)))
        (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) (Spec.map (RSL.psi s l)) ∧
      IsPullback iW (bcE D e φ) (bcE D e (RSL.phi s l)) iP ∧
      IsPullback iW₀ (bcJ₀ D e j₀ φ) (bcJ₀ D e j₀ (RSL.phi s l)) iW ∧
      iW₀ ≫ pullback.fst j₀ _ = pullback.fst j₀ _ ∧
      iP ≫ pullback.fst D.f _ = pullback.fst D.f _ ∧
      iW ≫ pullback.fst e _ = pullback.fst e _ ∧
      Spec.map (CommRingCat.ofHom φ) = Spec.map (RSL.psi s l) ≫ Spec.map (CommRingCat.ofHom (RSL.phi s l)) ∧
      ∃ (V : Scheme.{0}) (_ : IsAffine V) (g : V ⟶ bcW₀ D e j₀ (RSL.phi s l)) (_ : Etale g)
        (r : pullback g iW₀ ⟶ U), r ≫ j = pullback.snd g iW₀ ∧ u ∈ Set.range r := by
  intro φ
  let f := j₀ ≫ e ≫ D.f
  let σ := Spec.map (CommRingCat.ofHom φ)
  let σl (i : I₀ s) := Spec.map (CommRingCat.ofHom (RSL.phi s i))
  let dc := (RSL.Rf s).rightOp ⋙ Scheme.Spec
  let C := Scheme.Spec.mapCone (coneRightOpOfCocone (RSL.coc s))
  let H := isPullback_iterated j₀ e D.f σ
  have hC : IsLimit C :=
    isLimitOfPreserves Scheme.Spec (isLimitConeRightOpOfCocone _ (RSL.isColimitCoc s))
  have : ∀ i, IsAffine (dc.obj i) := fun i => inferInstanceAs (IsAffine (Spec _))
  have hdc : ∀ {i j : I₀ s} (a : i ⟶ j), dc.map a ≫ σl j = σl i := by
    intro i j a
    change Spec.map ((RSL.Rf s).map a.op) ≫ Spec.map (CommRingCat.ofHom (RSL.phi s j)) = _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact RingHom.congr_fun ((rsl_stage_facts s).1 a) x
  have hc : ∀ i, C.π.app i ≫ σl i = σ := by
    intro i
    change Spec.map ((RSL.coc s).ι.app (op i)) ≫ Spec.map (CommRingCat.ofHom (RSL.phi s i)) = _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact RingHom.congr_fun ((rsl_stage_facts s).2.1 i) x
  let j' := j ≫ H.isoPullback.hom
  have : Etale j' := inferInstanceAs (Etale (j ≫ H.isoPullback.hom))
  obtain ⟨l, V, hV, g, hg, r, hr, hu⟩ :=
    exists_stage_etale_nbhd dc σl hdc hC σ hc f j' u
  let v := Spec.map (RSL.psi s l)
  have hv : σ = v ≫ σl l := (hc l).symm
  obtain ⟨iP, iW, iW₀, hP, hJ, hA, hPf, hJf, hf⟩ :=
    bc_stage_squares D e j₀ (RSL.phi s l) φ v hv
  let Hl := isPullback_iterated j₀ e D.f (σl l)
  let gl := g ≫ Hl.isoPullback.inv
  let m := pullback.lift (pullback.fst f σ) (pullback.snd f σ ≫ C.π.app l)
    (by rw [Category.assoc, hc, pullback.condition])
  have hpull : iW₀ ≫ Hl.isoPullback.hom = H.isoPullback.hom ≫ m := by
    apply pullback.hom_ext
    · rw [Category.assoc, Hl.isoPullback_hom_fst, Category.assoc, pullback.lift_fst,
        H.isoPullback_hom_fst]
      exact hf
    · have hHo : H.isoPullback.hom ≫ pullback.snd f σ = bcPi D e j₀ φ :=
        H.isoPullback_hom_snd
      have hHl : Hl.isoPullback.hom ≫ pullback.snd f (σl l) = bcPi D e j₀ (RSL.phi s l) :=
        Hl.isoPullback_hom_snd
      rw [Category.assoc, hHl, Category.assoc, pullback.lift_snd, reassoc_of% hHo]
      exact (hA.paste_vert (hJ.paste_vert hP)).w
  have hQ : IsPullback (pullback.fst g m) (pullback.snd g m ≫ H.isoPullback.inv) gl iW₀ :=
    (IsPullback.of_hasPullback g m).of_iso (Iso.refl _) (Iso.refl _) H.isoPullback.symm
      Hl.isoPullback.symm (by simp) (by simp) (by rfl) (by
        change m ≫ Hl.isoPullback.inv = H.isoPullback.inv ≫ iW₀
        rw [← cancel_mono Hl.isoPullback.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Category.assoc, hpull, Iso.inv_hom_id_assoc])
  let E := hQ.isoPullback
  have hEt : Etale gl := inferInstanceAs (Etale (g ≫ Hl.isoPullback.inv))
  refine ⟨l, iP, iW, iW₀, hP, hJ, hA, hf, hPf, hJf, hv, V, hV, gl, hEt, E.inv ≫ r, ?_, ?_⟩
  · have hr' : r ≫ j = pullback.snd g m ≫ H.isoPullback.inv := by
      apply (cancel_mono H.isoPullback.hom).mp
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, j'] using hr
    rw [Category.assoc, hr', hQ.isoPullback_inv_snd]
  · obtain ⟨x, hx⟩ := hu
    refine ⟨E.hom x, ?_⟩
    change (E.hom ≫ E.inv ≫ r) x = u
    rw [Iso.hom_inv_id_assoc]
    exact hx

end WeilConjectures.Etale
end

end
