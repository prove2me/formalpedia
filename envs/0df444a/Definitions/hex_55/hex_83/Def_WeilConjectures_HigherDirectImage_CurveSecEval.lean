-- Prove2me | Definitions.hex_55.hex_83.Def_WeilConjectures_HigherDirectImage_CurveSecEval
-- name    : WeilConjectures_HigherDirectImage_CurveSecEval
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:40.311292+00:00
-- url     : https://prove2.me/theorems/558338fe-e8a1-5f0b-8643-a2f399ce9dda
-- title:
--   Evaluation along a section
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. The file introduces `secEval`, `secPull` ($R\to\Gamma(X,V)$, a splitting) and `secCompl` (the complement of $\sigma(\operatorname{Spec}R)$, open for $c$ separated); it describes the prime ideal of a point of an affine open through germs.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_dd.hex_12.Def_WeilConjectures_Etale_MayerVietorisEtaleComplement
import Definitions.hex_bf.hex_58.Def_WeilConjectures_HigherDirectImage_CurveMVClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Evaluation along a section -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

section General

variable {X : Scheme.{0}}

lemma mem_primeIdealOf_iff {V : X.Opens} (hV : IsAffineOpen V) (x : V) (f : Γ(X, V)) :
    f ∈ (hV.primeIdealOf x).asIdeal ↔ ¬ IsUnit (X.presheaf.germ V x x.2 f) := by
  rw [← Scheme.mem_basicOpen', ← hV.fromSpec_primeIdealOf x, ← Scheme.Hom.mem_preimage,
    hV.fromSpec_preimage_basicOpen]
  exact ((not_congr (PrimeSpectrum.mem_basicOpen _ _)).trans not_not).symm

lemma primeIdealOf_injective {V : X.Opens} (hV : IsAffineOpen V) :
    Function.Injective hV.primeIdealOf := by
  intro x y h
  apply Subtype.ext
  rw [← hV.fromSpec_primeIdealOf x, ← hV.fromSpec_primeIdealOf y, h]

end General

lemma primeIdealOf_top_spec {R : Type} [CommRing R] (q : Spec (.of R)) :
    ((isAffineOpen_top (Spec (.of R))).primeIdealOf ⟨q, trivial⟩).asIdeal =
      q.asIdeal.comap (Scheme.ΓSpecIso (.of R)).hom.hom := by
  ext f
  rw [mem_primeIdealOf_iff, Ideal.mem_comap]
  change ¬ IsUnit ((Spec (.of R)).presheaf.germ ⊤ q trivial f) ↔ _
  rw [← (Spec (.of R)).mem_basicOpen f q trivial, basicOpen_eq_of_affine']
  exact (not_congr (PrimeSpectrum.mem_basicOpen _ _)).trans not_not

lemma secMvInter_w {X : Scheme.{0}} (U V : X.Opens) :
    mvInterToU U V ≫ U.ι = mvInterToV U V ≫ V.ι :=
  ((WeilConjectures.Etale.etaleInter_isPullback (opensEt U) (opensEt V)).map
    (Scheme.Etale.forget X ⋙ Over.forget X)).w

section Sec

variable {R : Type} [CommRing R] {X : Scheme.{0}} (c : X ⟶ Spec (.of R))
  (σ : Spec (.of R) ⟶ X)

/-- Evaluation `Γ(X, V) → R` along the section. -/
def secEval (V : X.Opens) (hV : ⊤ ≤ σ ⁻¹ᵁ V) : Γ(X, V) →+* R :=
  (Scheme.ΓSpecIso (.of R)).hom.hom.comp (σ.appLE V ⊤ hV).hom

/-- The map `R → Γ(X, V)` induced by `c`. -/
def secPull (V : X.Opens) : R →+* Γ(X, V) :=
  (c.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom

lemma appLE_top_eq_id {S : Scheme.{0}} (h : S ⟶ S) (hh : h = 𝟙 S) (e : (⊤ : S.Opens) ≤ h ⁻¹ᵁ ⊤)
    (a : Γ(S, ⊤)) : h.appLE ⊤ ⊤ e a = a := by
  subst hh
  simp [Scheme.Hom.appLE]

variable {c σ}

lemma secEval_secPull (hσ : σ ≫ c = 𝟙 _) (V : X.Opens) (hV : ⊤ ≤ σ ⁻¹ᵁ V) (r : R) :
    secEval σ V hV (secPull c V r) = r := by
  have h := Scheme.Hom.appLE_comp_appLE σ c ⊤ V ⊤ le_top hV
  change (Scheme.ΓSpecIso _).hom ((c.appLE ⊤ V le_top ≫ σ.appLE V ⊤ hV)
    ((Scheme.ΓSpecIso _).inv r)) = r
  rw [h, appLE_top_eq_id _ hσ]
  simp

lemma secEval_surjective (hσ : σ ≫ c = 𝟙 _) (V : X.Opens) (hV : ⊤ ≤ σ ⁻¹ᵁ V) :
    Function.Surjective (secEval σ V hV) :=
  fun r ↦ ⟨secPull c V r, secEval_secPull hσ V hV r⟩

lemma isClosed_range_sec [IsSeparated c] (hσ : σ ≫ c = 𝟙 _) : IsClosed (Set.range σ) := by
  have : IsClosedImmersion (σ ≫ c) := by rw [hσ]; infer_instance
  have := IsClosedImmersion.of_comp σ c
  exact σ.isClosedEmbedding.isClosed_range

variable (σ) in

/-- The open complement of the image of the section. -/
def secCompl (hZ : IsClosed (Set.range σ)) : X.Opens := ⟨(Set.range σ)ᶜ, hZ.isOpen_compl⟩

lemma secCompl_sup (hZ : IsClosed (Set.range σ)) {V : X.Opens} (hV : ⊤ ≤ σ ⁻¹ᵁ V) :
    secCompl σ hZ ⊔ V = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  rw [TopologicalSpace.Opens.mem_sup]
  by_cases hy : y ∈ Set.range σ
  · obtain ⟨q, rfl⟩ := hy
    exact Or.inr (hV trivial)
  · exact Or.inl hy

end Sec

end WeilConjectures.HigherDirectImage.Curve


