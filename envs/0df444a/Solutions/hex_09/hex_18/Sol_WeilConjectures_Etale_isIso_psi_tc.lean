-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_psi_tc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:54.722178+00:00
-- url     : https://prove2.me/submissions/4f1f3fa9-d04a-49f9-a25c-547cca98ea48

import Mathlib
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Theorems.hex_d5.hex_05.Thm_WeilConjectures_Etale_etale_algHom_ext_of_isLocalRing
import Theorems.hex_b9.hex_df.Thm_WeilConjectures_Etale_exists_etale_lift_OSh

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_psi_tc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

namespace WeilConjectures.Etale.RSL3B1

section Top

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

private def topN : Nbhd s := ⟨Scheme.Etale.mk (𝟙 S), Over.homMk s (Category.comp_id s)⟩

private def toTop (W : Nbhd s) : W ⟶ topN s :=
  ⟨MorphismProperty.Over.homMk W.1.hom (Category.comp_id _), by
    refine Over.OverMorphism.ext ?_
    change W.2.left ≫ W.1.hom = s
    exact Over.w W.2⟩

private def cC : Γ(S, ⊤) ⟶ OSh s := colimit.ι (shDiagram s) (op (topN s))

private lemma appTop_ι (W : Nbhd s) : W.1.hom.appTop ≫ colimit.ι (shDiagram s) (op W) = cC s :=
  colimit.w (shDiagram s) (toTop s W).op

end Top

private lemma isoSpec_inv_appTop' (X : Scheme.{u}) [IsAffine X] :
    X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
  rw [← cancel_epi (Scheme.ΓSpecIso Γ(X, ⊤)).hom, Iso.hom_inv_id, ← Scheme.toSpecΓ_appTop,
    ← Scheme.Hom.comp_appTop]
  change (X.isoSpec.inv ≫ X.isoSpec.hom).appTop = _
  rw [Iso.inv_hom_id, Scheme.Hom.id_appTop]

private lemma rho_shToΩ {X X' : Scheme.{u}} (g : X' ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s' : Spec (.of Ω) ⟶ X') : rho g s' ≫ shToΩ s' = shToΩ (s' ≫ g) := by
  apply colimit.hom_ext
  intro V
  rw [reassoc_of% (ι_rho g s' V.unop), ι_shToΩ, ι_shToΩ]
  change (bcFst g s' V.unop).appTop ≫
      ((fiberCompEquiv g s' V.unop.1 V.unop.2).left).appTop ≫ _ = V.unop.2.left.appTop ≫ _
  rw [← Category.assoc, ← Scheme.Hom.comp_appTop]
  congr 2
  simp [fiberCompEquiv]

section Main

variable {V : Scheme.{u}} {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (v : Spec (.of Ω₀) ⟶ V)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (OSh v))

private lemma sig_appTop (W : Nbhd v) [IsAffine W.1.left] :
    (sig v W).appTop ≫ (Scheme.ΓSpecIso (OSh v)).hom = colimit.ι (shDiagram v) (op W) := by
  rw [sig, Scheme.Hom.comp_appTop, isoSpec_inv_appTop', Category.assoc,
    Scheme.ΓSpecIso_naturality]
  exact Iso.inv_hom_id_assoc _ _

private lemma sig_hom (W : Nbhd v) [IsAffine W.1.left] : sig v W ≫ W.1.hom = tc v := by
  obtain ⟨k, ⟨b⟩⟩ := exists_I₀_hom v W
  have : IsAffine ((J₀ v).obj k).1.left := ((incl v).obj k).2
  rw [← sig_comp v W ((J₀ v).obj k) b, Category.assoc]
  have hw : b.1.left ≫ W.1.hom = ((J₀ v).obj k).1.hom := MorphismProperty.Over.w b.1
  rw [hw, ← htc v k, cD_π_app]
  rfl

private def nbhdN (W : ANbhd v) : Nbhd (s' ≫ tc v) :=
  ⟨W.1.1, Over.homMk (s' ≫ @sig _ _ _ _ v W.1 W.2) (by
    change (s' ≫ @sig _ _ _ _ v W.1 W.2) ≫ W.1.1.hom = s' ≫ tc v
    rw [Category.assoc, @sig_hom _ _ _ _ v W.1 W.2])⟩

private def nbhdMap {W W' : ANbhd v} (a : W' ⟶ W) : nbhdN v s' W' ⟶ nbhdN v s' W :=
  ⟨a.hom.1, by
    refine Over.OverMorphism.ext ?_
    change (s' ≫ @sig _ _ _ _ v W'.1 W'.2) ≫ a.hom.1.left = s' ≫ @sig _ _ _ _ v W.1 W.2
    rw [Category.assoc, @sig_comp _ _ _ _ v W.1 W'.1 W.2 W'.2 a.hom]⟩

private def sigma0 : OSh v ⟶ OSh (s' ≫ tc v) :=
  (isColimitA v).desc
    { pt := OSh (s' ≫ tc v)
      ι :=
        { app W := colimit.ι (shDiagram (s' ≫ tc v)) (op (nbhdN v s' W.unop))
          naturality {W W'} a := by
            change a.unop.hom.1.left.appTop ≫ _ = _ ≫ 𝟙 _
            rw [Category.comp_id]
            exact colimit.w (shDiagram (s' ≫ tc v)) (nbhdMap v s' a.unop).op } }

private lemma ι_sigma0 (W : ANbhd v) :
    colimit.ι (shDiagram v) (op W.1) ≫ sigma0 v s' =
      colimit.ι (shDiagram (s' ≫ tc v)) (op (nbhdN v s' W)) :=
  (isColimitA v).fac _ (op W)

private def zeta : OSh v ⟶ CommRingCat.of Ω :=
  (Scheme.ΓSpecIso (OSh v)).inv ≫ s'.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom

private lemma sigma0_shToΩ : sigma0 v s' ≫ shToΩ (s' ≫ tc v) = zeta v s' := by
  apply (isColimitA v).hom_ext
  intro W
  have : IsAffine W.unop.1.1.left := W.unop.2
  change colimit.ι (shDiagram v) (op W.unop.1) ≫ _ = colimit.ι (shDiagram v) (op W.unop.1) ≫ _
  rw [reassoc_of% (ι_sigma0 v s' W.unop), ι_shToΩ, ← sig_appTop v W.unop.1]
  change (s' ≫ sig v W.unop.1).appTop ≫ _ = _
  rw [Scheme.Hom.comp_appTop, zeta]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private def graph (W : ANbhd v) : Spec (OSh v) ⟶ pullback W.1.1.hom (tc v) :=
  pullback.lift (@sig _ _ _ _ v W.1 W.2) (𝟙 _) (by
    rw [@sig_hom _ _ _ _ v W.1 W.2, Category.id_comp])

private def graphN (W : ANbhd v) : topN s' ⟶ (bcN (tc v) s').obj (nbhdN v s' W) :=
  ⟨MorphismProperty.Over.homMk (graph v W) (pullback.lift_snd _ _ _), by
    refine Over.OverMorphism.ext ?_
    change s' ≫ graph v W = (fiberCompEquiv (tc v) s' (nbhdN v s' W).1 (nbhdN v s' W).2).left
    apply pullback.hom_ext <;> simp [graph, fiberCompEquiv, nbhdN]⟩

private def cTop : OSh v ⟶ OSh s' := (Scheme.ΓSpecIso (OSh v)).inv ≫ cC s'

private lemma sigma0_rho : sigma0 v s' ≫ rho (tc v) s' = cTop v s' := by
  apply (isColimitA v).hom_ext
  intro W
  have : IsAffine W.unop.1.1.left := W.unop.2
  change colimit.ι (shDiagram v) (op W.unop.1) ≫ _ = colimit.ι (shDiagram v) (op W.unop.1) ≫ _
  rw [reassoc_of% (ι_sigma0 v s' W.unop), ι_rho,
    ← colimit.w (shDiagram s') (graphN v s' W.unop).op, ← sig_appTop v W.unop.1, cTop]
  change (bcFst (tc v) s' (nbhdN v s' W.unop)).appTop ≫ (graph v W.unop).appTop ≫ cC s' = _
  rw [← Category.assoc, ← Scheme.Hom.comp_appTop]
  change (graph v W.unop ≫ pullback.fst _ _).appTop ≫ _ = _
  rw [graph, pullback.lift_fst]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private def algW (W' : Nbhd s') : OSh v ⟶ Γ(W'.1.left, ⊤) :=
  (Scheme.ΓSpecIso (OSh v)).inv ≫ W'.1.hom.appTop

private lemma algW_eval (W' : Nbhd s') : algW v s' W' ≫ evalAt s' W' = zeta v s' := by
  rw [algW, evalAt, zeta, Category.assoc, ← Category.assoc W'.1.hom.appTop,
    ← Scheme.Hom.comp_appTop]
  congr 3
  exact Over.w W'.2

private lemma etale_algW (W' : Nbhd s') [hW : IsAffine W'.1.left] : (algW v s' W').hom.Etale := by
  have : IsAffine ((𝟭 Scheme).obj W'.1.left) := hW
  have : IsAffine ((Functor.fromPUnit (Spec (OSh v))).obj W'.1.right) :=
    (inferInstance : IsAffine (Spec (OSh v)))
  have h1 : W'.1.hom.appTop.hom.Etale := HasRingHomProperty.appTop (P := @Etale) W'.1.hom W'.1.prop
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (Scheme.ΓSpecIso (OSh v)).symm.commRingCatIsoToRingEquiv.bijective) h1

private lemma hom_ext_etale {R A T : CommRingCat.{u}} {K : Type u} [Field K] [IsLocalRing T]
    (α : R ⟶ A) (hα : α.hom.Etale) (σ : R ⟶ T) (φ : T ⟶ CommRingCat.of K)
    (hφ : ∀ x, φ x = 0 ↔ x ∈ IsLocalRing.maximalIdeal T) (f₁ f₂ : A ⟶ T)
    (h₁ : α ≫ f₁ = σ) (h₂ : α ≫ f₂ = σ) (h : f₁ ≫ φ = f₂ ≫ φ) : f₁ = f₂ := by
  let _ : Algebra R A := α.hom.toAlgebra
  let _ : Algebra R T := σ.hom.toAlgebra
  have : Algebra.Etale R A := hα
  let χ₁ : A →ₐ[R] T :=
    { f₁.hom with commutes' := fun r ↦ by change f₁ (α r) = σ r; rw [← h₁]; rfl }
  let χ₂ : A →ₐ[R] T :=
    { f₂.hom with commutes' := fun r ↦ by change f₂ (α r) = σ r; rw [← h₂]; rfl }
  have := WeilConjectures.Etale.etale_algHom_ext_of_isLocalRing φ.hom hφ (χ₁ := χ₁) (χ₂ := χ₂)
    (fun a ↦ ConcreteCategory.congr_hom h a)
  ext a
  exact congrArg (fun χ : A →ₐ[R] T ↦ χ a) this

private lemma exists_chi (W' : ANbhd s') : ∃ χ : Γ(W'.1.1.left, ⊤) ⟶ OSh (s' ≫ tc v),
    algW v s' W'.1 ≫ χ = sigma0 v s' ∧ χ ≫ shToΩ (s' ≫ tc v) = evalAt s' W'.1 := by
  have : IsAffine W'.1.1.left := W'.2
  let _ : Algebra (OSh v) Γ(W'.1.1.left, ⊤) := (algW v s' W'.1).hom.toAlgebra
  let _ : Algebra (OSh v) (OSh (s' ≫ tc v)) := (sigma0 v s').hom.toAlgebra
  have : Algebra.Etale (OSh v) Γ(W'.1.1.left, ⊤) := etale_algW v s' W'.1
  have hβ : (evalAt s' W'.1).hom.comp (algebraMap (OSh v) Γ(W'.1.1.left, ⊤)) =
      (shToΩ (s' ≫ tc v)).hom.comp (algebraMap (OSh v) (OSh (s' ≫ tc v))) := by
    have := congrArg CommRingCat.Hom.hom ((algW_eval v s' W'.1).trans (sigma0_shToΩ v s').symm)
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at this
    exact this
  obtain ⟨χ, hχ⟩ := WeilConjectures.Etale.exists_etale_lift_OSh (s' ≫ tc v) (R := OSh v)
    (A := Γ(W'.1.1.left, ⊤)) (evalAt s' W'.1).hom hβ
  refine ⟨CommRingCat.ofHom χ.toRingHom, ?_, ?_⟩
  · ext x
    exact χ.commutes x
  · ext x
    exact hχ x

private def chi (W' : ANbhd s') : Γ(W'.1.1.left, ⊤) ⟶ OSh (s' ≫ tc v) := (exists_chi v s' W').choose

private lemma chi_alg (W' : ANbhd s') : algW v s' W'.1 ≫ chi v s' W' = sigma0 v s' :=
  (exists_chi v s' W').choose_spec.1

private lemma chi_shToΩ (W' : ANbhd s') : chi v s' W' ≫ shToΩ (s' ≫ tc v) = evalAt s' W'.1 :=
  (exists_chi v s' W').choose_spec.2

private lemma hφT (x : OSh (s' ≫ tc v)) :
    shToΩ (s' ≫ tc v) x = 0 ↔ x ∈ IsLocalRing.maximalIdeal (OSh (s' ≫ tc v)) :=
  (mem_maximalIdeal_iff _ x).symm

private lemma chi_naturality {W W' : ANbhd s'} (a : W' ⟶ W) :
    a.hom.1.left.appTop ≫ chi v s' W' = chi v s' W := by
  have : IsAffine W.1.1.left := W.2
  refine hom_ext_etale (algW v s' W.1) (etale_algW v s' W.1) (sigma0 v s')
    (shToΩ (s' ≫ tc v)) (hφT v s') _ _ ?_ (chi_alg v s' W) ?_
  · have hw : a.hom.1.left ≫ W.1.1.hom = W'.1.1.hom := MorphismProperty.Over.w a.hom.1
    rw [← chi_alg v s' W', algW, algW, ← hw, Scheme.Hom.comp_appTop]
    simp only [Category.assoc]
  · rw [Category.assoc, chi_shToΩ, chi_shToΩ]
    exact evalAt_naturality s' a.hom

private def lam : OSh s' ⟶ OSh (s' ≫ tc v) :=
  (isColimitA s').desc
    { pt := OSh (s' ≫ tc v)
      ι :=
        { app W := chi v s' W.unop
          naturality {W W'} a := by
            change a.unop.hom.1.left.appTop ≫ _ = _ ≫ 𝟙 _
            rw [Category.comp_id]
            exact chi_naturality v s' a.unop } }

private lemma ι_lam (W : ANbhd s') : colimit.ι (shDiagram s') (op W.1) ≫ lam v s' = chi v s' W :=
  (isColimitA s').fac _ (op W)

private lemma lam_shToΩ : lam v s' ≫ shToΩ (s' ≫ tc v) = shToΩ s' := by
  apply (isColimitA s').hom_ext
  intro W
  change colimit.ι (shDiagram s') (op W.unop.1) ≫ _ = colimit.ι (shDiagram s') (op W.unop.1) ≫ _
  rw [reassoc_of% (ι_lam v s' W.unop), chi_shToΩ, ι_shToΩ]

private lemma lam_rho : lam v s' ≫ rho (tc v) s' = 𝟙 _ := by
  apply (isColimitA s').hom_ext
  intro W
  have : IsAffine W.unop.1.1.left := W.unop.2
  change colimit.ι (shDiagram s') (op W.unop.1) ≫ _ = colimit.ι (shDiagram s') (op W.unop.1) ≫ _
  rw [reassoc_of% (ι_lam v s' W.unop), Category.comp_id]
  refine hom_ext_etale (algW v s' W.unop.1) (etale_algW v s' W.unop.1) (cTop v s') (shToΩ s')
    (fun x ↦ (mem_maximalIdeal_iff s' x).symm) _ _ ?_ ?_ ?_
  · rw [reassoc_of% (chi_alg v s' W.unop), sigma0_rho]
  · rw [algW, cTop, Category.assoc, appTop_ι]
  · rw [Category.assoc, rho_shToΩ, chi_shToΩ, ι_shToΩ]

private lemma cC_eq [IsAffine V] :
    cC (s' ≫ tc v) = (tc v).appTop ≫ (Scheme.ΓSpecIso (OSh v)).hom ≫ sigma0 v s' := by
  have : IsAffine (topN v).1.left := (inferInstance : IsAffine V)
  let W : ANbhd v := ⟨topN v, this⟩
  have h1 : (tc v).appTop = (sig v (topN v)).appTop := by
    rw [← sig_hom v (topN v)]
    exact congrArg Scheme.Hom.appTop (Category.comp_id _)
  rw [h1, reassoc_of% (sig_appTop v (topN v)), ι_sigma0 v s' W, ← appTop_ι (s' ≫ tc v) (nbhdN v s' W)]
  change Scheme.Hom.appTop (𝟙 V) ≫ _ = _
  rw [Scheme.Hom.id_appTop, Category.id_comp]

private lemma rho_lam [IsAffine V] : rho (tc v) s' ≫ lam v s' = 𝟙 _ := by
  apply (isColimitA (s' ≫ tc v)).hom_ext
  intro B
  have : IsAffine B.unop.1.1.left := B.unop.2
  change colimit.ι (shDiagram (s' ≫ tc v)) (op B.unop.1) ≫ _ =
    colimit.ι (shDiagram (s' ≫ tc v)) (op B.unop.1) ≫ _
  rw [Category.comp_id]
  have : IsAffine ((𝟭 Scheme).obj B.unop.1.1.left) := B.unop.2
  have : IsAffine ((Functor.fromPUnit V).obj B.unop.1.1.right) := (inferInstance : IsAffine V)
  have hα : B.unop.1.1.hom.appTop.hom.Etale :=
    HasRingHomProperty.appTop (P := @Etale) B.unop.1.1.hom B.unop.1.1.prop
  have hTop : cC s' ≫ lam v s' = (Scheme.ΓSpecIso (OSh v)).hom ≫ sigma0 v s' := by
    have : IsAffine (topN s').1.left := (inferInstance : IsAffine (Spec (OSh v)))
    let W : ANbhd s' := ⟨topN s', this⟩
    rw [cC, ι_lam v s' W, ← chi_alg v s' W, algW]
    change chi v s' W = (Scheme.ΓSpecIso (OSh v)).hom ≫ (Scheme.ΓSpecIso (OSh v)).inv ≫
      Scheme.Hom.appTop (𝟙 (Spec (OSh v))) ≫ chi v s' W
    rw [Scheme.Hom.id_appTop, Category.id_comp, Iso.hom_inv_id_assoc]
  refine hom_ext_etale B.unop.1.1.hom.appTop hα (cC (s' ≫ tc v)) (shToΩ (s' ≫ tc v))
    (hφT v s') _ _ ?_ (appTop_ι (s' ≫ tc v) B.unop.1) ?_
  · rw [reassoc_of% (appTop_ι (s' ≫ tc v) B.unop.1), cC_eq v s', Category.assoc, Category.assoc,
      reassoc_of% (sigma0_rho v s'), cTop, Category.assoc, hTop, Iso.inv_hom_id_assoc]
  · rw [Category.assoc, Category.assoc, lam_shToΩ, rho_shToΩ]

end Main

end WeilConjectures.Etale.RSL3B1

open WeilConjectures WeilConjectures.Etale in

/-- Strict henselizations of a strict henselization -/
theorem _root_.solution {V : Scheme.{u}} [IsAffine V] {Ω₀ : Type u} [Field Ω₀]
    [IsSepClosed Ω₀] (v : Spec (.of Ω₀) ⟶ V) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s' : Spec (.of Ω) ⟶ Spec (OSh v)) : IsIso (psi (tc v) s') := by
  have : IsIso (rho (tc v) s') := ⟨⟨WeilConjectures.Etale.RSL3B1.lam v s',
    WeilConjectures.Etale.RSL3B1.rho_lam v s', WeilConjectures.Etale.RSL3B1.lam_rho v s'⟩⟩
  rw [psi]
  infer_instance
end

end
