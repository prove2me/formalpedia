-- Prove2me | Definitions.hex_df.hex_4a.Def_WeilConjectures_TraceFormula_ExactResolutionLift
-- name    : WeilConjectures_TraceFormula_ExactResolutionLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T15:48:34.642485+00:00
-- url     : https://prove2.me/theorems/df4a3680-12f7-52a1-8623-3ef9c2e2e7e0
-- title:
--   Lifting a map along a complex that is only an exact resolution to an injective resolution
-- statement:
--   Let $\mathcal C$ be an abelian category, $K$ a cochain complex indexed by $\mathbb N$ with a monomorphism $e:Z\to K^0$ such that $Z\to K^0\to K^1$ and all $K^n\to K^{n+1}\to K^{n+2}$ are exact (an exact, not necessarily injective, resolution of $Z$), $f:Z\to Y$ and $I$ an injective resolution of $Y$. Then there is a cochain map $K\to I$ over $f$ (`descE`), built degree by degree by injectivity as Mathlib's `InjectiveResolution.desc`, whose degree-0 component satisfies $e\circ\mathrm{descE}^0=f\circ\iota_I^0$.
--
--   For an exact additive functor $G$ and injective resolutions $R$ of $Y$ and $R'$ of $G(Y)$, $G(R)$ is such a resolution of $G(Y)$ (with $G(\iota_R)$ a monomorphism, instance `mono_eG`), which gives a map $\psi:G(R)\to R'$ with $G(\iota_R)\circ\psi^0=\iota_{R'}$ (`descG`).
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lifting a map along a complex that is only an exact resolution to an injective resolution -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C]

section

variable (K : CochainComplex C ℕ) {Z : C} (e : Z ⟶ K.X 0) [Mono e] (he : e ≫ K.d 0 1 = 0)
  (h₀ : (ShortComplex.mk _ _ he).Exact)
  (hs : ∀ n, (ShortComplex.mk _ _ (K.d_comp_d n (n + 1) (n + 2))).Exact)
  {Y : C} (f : Z ⟶ Y) (I : InjectiveResolution Y)

/-- Degree `0` of `descE`: a factorization of `f ≫ I.ι.f 0` through the monomorphism `e`. -/
def descEZero : K.X 0 ⟶ I.cocomplex.X 0 := Injective.factorThru (f ≫ I.ι.f 0) e

@[reassoc (attr := simp)]
lemma comp_descEZero : e ≫ descEZero K e f I = f ≫ I.ι.f 0 := Injective.comp_factorThru _ _

include h₀ in

/-- Degree `1` of `descE`, by exactness of `Z → K⁰ → K¹` and injectivity. -/
def descEOne : K.X 1 ⟶ I.cocomplex.X 1 :=
  h₀.descToInjective (descEZero K e f I ≫ I.cocomplex.d 0 1)
    (by dsimp; rw [comp_descEZero_assoc, I.ι_f_zero_comp_complex_d, Limits.comp_zero])

lemma descEOne_zero_comm :
    K.d 0 1 ≫ descEOne K e he h₀ f I = descEZero K e f I ≫ I.cocomplex.d 0 1 :=
  h₀.comp_descToInjective _ _

include hs in

/-- Degrees `≥ 2` of `descE`, by exactness of `Kⁿ → Kⁿ⁺¹ → Kⁿ⁺²` and injectivity. -/
def descESucc (n : ℕ) (g : K.X n ⟶ I.cocomplex.X n) (g' : K.X (n + 1) ⟶ I.cocomplex.X (n + 1))
    (w : K.d n (n + 1) ≫ g' = g ≫ I.cocomplex.d n (n + 1)) :
    Σ' g'' : K.X (n + 2) ⟶ I.cocomplex.X (n + 2),
      K.d (n + 1) (n + 2) ≫ g'' = g' ≫ I.cocomplex.d (n + 1) (n + 2) :=
  ⟨(hs n).descToInjective (g' ≫ I.cocomplex.d (n + 1) (n + 2)) (by simp [reassoc_of% w]),
    (hs n).comp_descToInjective _ _⟩

/-- A cochain map `K ⟶ I.cocomplex` over `f`, for `K` an exact resolution of `Z`. -/
def descE : K ⟶ I.cocomplex :=
  CochainComplex.mkHom _ _ (descEZero K e f I) (descEOne K e he h₀ f I)
    (descEOne_zero_comm K e he h₀ f I).symm
    fun n ⟨g, g', w⟩ => ⟨(descESucc K hs I n g g' w.symm).1, (descESucc K hs I n g g' w.symm).2.symm⟩

@[reassoc (attr := simp)]
lemma comp_descE_f_zero : e ≫ (descE K e he h₀ hs f I).f 0 = f ≫ I.ι.f 0 := by
  simp [descE]

end

section

variable {D : Type*} [Category* D] [Abelian D] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] {Y : C} (R : InjectiveResolution Y)
  (R' : InjectiveResolution (G.obj Y))

/-- `G` applied to the degree-`0` map of the resolution `R`, typed as a map from `G Y`. -/
abbrev eG : G.obj Y ⟶ ((G.mapHomologicalComplex _).obj R.cocomplex).X 0 := G.map (R.ι.f 0)

instance mono_eG : Mono (eG G R) := inferInstanceAs (Mono (G.map _))

omit [PreservesFiniteLimits G] [PreservesFiniteColimits G] in
lemma map_ι_f_zero_comp_d : eG G R ≫ ((G.mapHomologicalComplex _).obj R.cocomplex).d 0 1 = 0 := by
  simp [← G.map_comp]

/-- A map `G(R) ⟶ R'` of complexes over the identity of `G Y`, for an exact functor `G`. -/
def descG : (G.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex :=
  descE _ (eG G R) (map_ι_f_zero_comp_d G R) (R.exact₀.map G)
    (fun n => (R.exact_succ n).map G) (𝟙 _) R'

@[reassoc (attr := simp)]
lemma descG_comm : G.map (R.ι.f 0) ≫ (descG G R R').f 0 = R'.ι.f 0 :=
  (comp_descE_f_zero _ (eG G R) _ _ _ _ _).trans (Category.id_comp _)

end

end WeilConjectures.TraceFormula.Proj


