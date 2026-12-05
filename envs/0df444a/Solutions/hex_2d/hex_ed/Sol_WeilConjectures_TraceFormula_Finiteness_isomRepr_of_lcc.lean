-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isomRepr_of_lcc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:26.710005+00:00
-- url     : https://prove2.me/submissions/32066057-98e2-4435-ae10-72a6ef379105

import Mathlib
import Definitions.hex_d8.hex_f0.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy3
import Definitions.hex_de.hex_24.Def_WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isomRepr_of_lcc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X}

/-- Isomorphisms with a constant sheaf are representable -/
theorem _root_.solution (hL : IsFiniteLocallyConstant L) (M : Ab.{u + 1}) [Finite (ToType M)] :
    IsomRepr L M := by
  obtain ⟨M₀, _, _, ⟨eM⟩⟩ := exists_small_model M
  let V : X.Opens := ⟨Xg L M₀, isOpen_Xg M₀⟩
  let Uo : X.Etale := Scheme.Etale.mk V.ι
  let L' := Lr Uo.hom L
  have hLo : LocFramedOver L M₀ Uo := by
    intro u
    obtain ⟨W, f, hf, w₀, hw₀⟩ := u.2
    obtain ⟨y, -, hy⟩ := LocConstU.exists_pt_pullback (toTop W) (toTop Uo) w₀ u hw₀
    exact ⟨pullback (toTop W) (toTop Uo), pullback.snd _ _, frRes f (pullback.fst _ _),
      hf.restrict _, y, hy⟩
  obtain ⟨R⟩ := relRepr_global (locFramed_restr L hLo)
  let P' := R.P
  let Po : X.Etale := (etaleMap Uo.hom).obj P'
  have hzo : IsFrame (L := L) (W := Po) R.z := (isFrame_restr_iff Uo.hom L R.z).1 R.frame
  have hVf : IsFinite V.ι := isFinite_ι_of_isClosed V (isClosed_Xg hL M₀)
  have hPf : IsFinite P'.hom := by
    have := R.finite
    have e := MorphismProperty.Over.w R.π
    change R.π.left ≫ 𝟙 _ = P'.hom at e
    rw [← e, Category.comp_id]
    exact this
  have hPe : AlgebraicGeometry.Etale P'.hom := P'.prop
  refine ⟨Po.left, Po.hom, ?_, ?_, ⟨pullbackIso_of_frame eM R.z hzo⟩, ?_⟩
  · change IsFinite (P'.hom ≫ V.ι)
    infer_instance
  · exact Po.prop
  · intro W w hw ⟨ψ⟩
    obtain ⟨f, hf⟩ := exists_frame_of_pullbackIso eM w ψ
    have hr : Set.range w ⊆ Set.range V.ι := by
      rintro _ ⟨y, rfl⟩
      exact (mem_range_ι' V _).2 ⟨Scheme.Etale.mk w, f, hf, y, rfl⟩
    let w' := IsOpenImmersion.lift V.ι w hr
    have hw' : w' ≫ V.ι = w := IsOpenImmersion.lift_fac _ _ _
    have : AlgebraicGeometry.Etale w' := by
      have : AlgebraicGeometry.Etale (w' ≫ V.ι) := by rw [hw']; exact hw
      exact AlgebraicGeometry.Etale.of_comp _ V.ι
    let W' : (V : Scheme.{u}).Etale := Scheme.Etale.mk w'
    let eW : (etaleMap Uo.hom).obj W' ≅ Scheme.Etale.mk w :=
      MorphismProperty.Over.isoMk (Iso.refl _) (by
        change 𝟙 _ ≫ w = w' ≫ V.ι
        rw [Category.id_comp, hw'])
    have hf' : IsFrame (L := L') (frRes f eW.hom) :=
      (isFrame_restr_iff Uo.hom L _).2 (hf.restrict _)
    obtain ⟨t, -, -⟩ := R.surj (toTop W') _ hf'
    refine ⟨t.left, ?_⟩
    change t.left ≫ P'.hom ≫ V.ι = w
    rw [← Category.assoc, MorphismProperty.Over.w t]
    exact hw'

end WeilConjectures.TraceFormula.Finiteness
end

end
