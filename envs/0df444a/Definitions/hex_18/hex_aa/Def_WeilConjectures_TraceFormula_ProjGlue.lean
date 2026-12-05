-- Prove2me | Definitions.hex_18.hex_aa.Def_WeilConjectures_TraceFormula_ProjGlue
-- name    : WeilConjectures_TraceFormula_ProjGlue
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:13:58.767998+00:00
-- url     : https://prove2.me/theorems/18aacd10-b77e-5f27-845a-5aa52a8a358f
-- title:
--   Gluing morphisms to projective space
-- statement:
--   For an open cover $(V_\alpha)$ of $T$ and, on each $V_\alpha$, coordinates $c_\alpha$ without common zero which agree on overlaps, the local morphisms $V_\alpha\to\mathbb P^M_R$ (`locPN`) glue to a morphism `gluePN` described on each $V_\alpha$ by $c_\alpha$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_75.hex_cf.Def_WeilConjectures_TraceFormula_ProjToPN

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gluing morphisms to projective space -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization Opposite

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] {M : ℕ} {T : Scheme.{0}}

/-- A section of `T` over `U`, as a global section of the open subscheme `U`. -/
abbrev onU (U : T.Opens) (s : Γ(T, U)) : Γ(U.toScheme, ⊤) :=
  U.ι.appLE U ⊤ (by simp) s

lemma basicOpen_onU (U : T.Opens) (s : Γ(T, U)) :
    U.toScheme.basicOpen (onU U s) = U.ι ⁻¹ᵁ T.basicOpen s := by
  rw [Scheme.basicOpen_appLE, top_inf_eq]

lemma image_preimage_of_le (U : T.Opens) {W : T.Opens} (h : W ≤ U) : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.2 h]

lemma injective_ι_appLE (U : T.Opens) {B : T.Opens} (hB : B ≤ U) :
    Function.Injective (U.ι.appLE B (U.ι ⁻¹ᵁ B) le_rfl) := by
  have hEq := image_preimage_of_le U hB
  have e : U.ι.appLE B (U.ι ⁻¹ᵁ B) le_rfl = T.presheaf.map (eqToHom hEq).op := by
    rw [Scheme.Opens.ι_appLE]
    rfl
  rw [e]
  exact (ConcreteCategory.bijective_of_isIso _).1

theorem Describes.of_openι {a : T ⟶ PS R M} {U : T.Opens} {c : Fin (M + 1) → Γ(T, U)}
    (hd : Describes (U.ι ≫ a) ⊤ (fun k ↦ onU U (c k))) : Describes a U c where
  preimage k := by
    have h1 := hd.preimage k
    rw [inf_top_eq, basicOpen_onU] at h1
    rw [← image_preimage_of_le U (inf_le_right : a ⁻¹ᵁ DX R M k ⊓ U ≤ U),
      ← image_preimage_of_le U (T.basicOpen_le (c k)), Scheme.Hom.preimage_inf,
      Scheme.Opens.ι_preimage_self, inf_top_eq, ← Scheme.Hom.comp_preimage, h1]
  ratio k j h := by
    let B := T.basicOpen (c k)
    have hB : B ≤ U := T.basicOpen_le (c k)
    apply injective_ι_appLE U hB
    have hW : U.ι ⁻¹ᵁ B ≤ U.toScheme.basicOpen (onU U (c k)) := by rw [basicOpen_onU]
    have e := hd.ratio_eq k j hW
    rw [map_mul, appLE_appLE, appLE_resT', appLE_resT']
    rw [appLE_resT, appLE_resT] at e
    exact e

section Glue

variable (f : T ⟶ Spec (.of R)) {ι : Type} (V : ι → T.Opens) (hV : ⨆ α, V α = ⊤)
  (c : ∀ α, Fin (M + 1) → Γ(T, V α)) (hc : ∀ α, ⨆ k, T.basicOpen (c α k) = V α)

/-- The open cover of `T` given by a family of opens with union `T`. -/
def coverOf : T.OpenCover where
  I₀ := ι
  X α := V α
  f α := (V α).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    have hx : x ∈ ⨆ α, V α := by rw [hV]; trivial
    obtain ⟨α, hα⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact ⟨α, by simpa using hα⟩

include hc in
lemma hc_onU (α : ι) : ⨆ k, (V α).toScheme.basicOpen (onU (V α) (c α k)) = ⊤ := by
  simp_rw [basicOpen_onU]
  rw [← Scheme.Hom.preimage_iSup, hc α, Scheme.Opens.ι_preimage_self]

/-- The morphism from `V α` to projective space given by the coordinates `c α`. -/
def locPN (α : ι) : (V α).toScheme ⟶ PS R M :=
  toPN ((V α).ι ≫ f) (fun k ↦ onU (V α) (c α k)) (hc_onU V c hc α)

variable (hcomp : ∀ α β, ∃ u : Γ(T, V α ⊓ V β), IsUnit u ∧ ∀ k,
    resT inf_le_left (c α k) = u * resT inf_le_right (c β k))

include hcomp in
lemma locPN_compat (α β : ι) :
    pullback.fst (V α).ι (V β).ι ≫ locPN f V c hc α =
      pullback.snd (V α).ι (V β).ι ≫ locPN f V c hc β := by
  let p₁ := pullback.fst (V α).ι (V β).ι
  let p₂ := pullback.snd (V α).ι (V β).ι
  have hw : p₁ ≫ (V α).ι = p₂ ≫ (V β).ι := pullback.condition
  have d1 : Describes (p₁ ≫ locPN f V c hc α) ⊤ (fun k ↦ p₁.appTop (onU (V α) (c α k))) :=
    (describes_toPN _ _ _).comp p₁
  have d2 : Describes (p₂ ≫ locPN f V c hc β) ⊤ (fun k ↦ p₂.appTop (onU (V β) (c β k))) :=
    (describes_toPN _ _ _).comp p₂
  obtain ⟨u, hu, hk⟩ := hcomp α β
  let h := p₁ ≫ (V α).ι
  have hle : (⊤ : (pullback (V α).ι (V β).ι).Opens) ≤ h ⁻¹ᵁ (V α ⊓ V β) := by
    rw [Scheme.Hom.preimage_inf]
    refine le_inf ?_ ?_
    · intro x _
      change (V α).ι (p₁ x) ∈ V α
      exact (p₁ x).2
    · intro x _
      change ((p₁ ≫ (V α).ι) x) ∈ V β
      rw [hw]
      exact (p₂ x).2
  have key : ∀ k, p₁.appTop (onU (V α) (c α k)) =
      h.appLE (V α ⊓ V β) ⊤ hle u * p₂.appTop (onU (V β) (c β k)) := by
    intro k
    have e1 : ∀ s, p₁.appTop (onU (V α) s) =
        h.appLE (V α) ⊤ (hle.trans (h.preimage_mono inf_le_left)) s := by
      intro s
      rw [onU, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      exact appLE_appLE p₁ (V α).ι _ _ s
    have e2 : ∀ s, p₂.appTop (onU (V β) s) =
        h.appLE (V β) ⊤ (hle.trans (h.preimage_mono inf_le_right)) s := by
      intro s
      rw [onU, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      refine (appLE_appLE p₂ (V β).ι _ _ s).trans ?_
      exact congrArg (fun φ : Γ(T, V β) ⟶ Γ(pullback (V α).ι (V β).ι, ⊤) ↦ φ s)
        (appLE_congr_hom hw.symm _ _ _ _)
    rw [e1, e2, ← appLE_resT' h hle inf_le_left, hk k, map_mul, appLE_resT' h hle inf_le_right]
  have d2' := d2.unit (h.appLE (V α ⊓ V β) ⊤ hle u) (hu.map _)
  have hv : (fun k ↦ h.appLE (V α ⊓ V β) ⊤ hle u * p₂.appTop (onU (V β) (c β k))) =
      fun k ↦ p₁.appTop (onU (V α) (c α k)) := funext fun k ↦ (key k).symm
  rw [hv] at d2'
  refine Describes.eq ?_ fun _ ↦ ⟨⊤, _, trivial, d1, d2'⟩
  rw [Category.assoc, Category.assoc, locPN, locPN, toPN_π, toPN_π, ← Category.assoc,
    ← Category.assoc, hw]

/-- The morphism to projective space obtained by gluing the local morphisms `locPN`. -/
def gluePN : T ⟶ PS R M :=
  (coverOf V hV).glueMorphisms (locPN f V c hc) (locPN_compat f V c hc hcomp)

lemma ι_gluePN (α : ι) : (V α).ι ≫ gluePN f V hV c hc hcomp = locPN f V c hc α :=
  (coverOf V hV).ι_glueMorphisms (locPN f V c hc) (locPN_compat f V c hc hcomp) α

lemma gluePN_π : gluePN f V hV c hc hcomp ≫ ProjSpace.π R M = f := by
  refine (coverOf V hV).hom_ext _ _ fun α ↦ ?_
  change (V α).ι ≫ _ ≫ _ = (V α).ι ≫ f
  rw [← Category.assoc, ι_gluePN, locPN, toPN_π]

theorem describes_gluePN (α : ι) : Describes (gluePN f V hV c hc hcomp) (V α) (c α) := by
  apply Describes.of_openι
  rw [ι_gluePN]
  exact describes_toPN _ _ _

end Glue

end WeilConjectures.TraceFormula.Proj


