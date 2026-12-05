-- Prove2me | Definitions.hex_5e.hex_db.Def_WeilConjectures_TraceFormula_FinitenessNormalRad
-- name    : WeilConjectures_TraceFormula_FinitenessNormalRad
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:39:03.269419+00:00
-- url     : https://prove2.me/theorems/5edb9349-f9fa-57e8-bdd9-b88aa81379e4
-- title:
--   Generic good compactifications
-- statement:
--   $\mathbb P^1_B\to\operatorname{Spec}B$ is smooth (instance); étale morphisms are locally quasi-finite; the base-changed cover is reduced over an integrally closed domain. `GenericGood` asks for smoothness of `hB` and étaleness of the boundary only over the generic point; `RadicialGenericHyp` asks for it after a radicial extension.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e8.hex_fd.Def_WeilConjectures_HigherDirectImage_CurveRqLccMain
import Definitions.hex_20.hex_6a.Def_WeilConjectures_TraceFormula_FinitenessNormalRadBC
import Definitions.hex_8a.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessNormalRadLoc
import Definitions.hex_21.hex_89.Def_WeilConjectures_TraceFormula_FinitenessNormalStein

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic good compactifications -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

universe u

theorem smooth_ι_P1_π_aux {B : Type u} [CommRing B] (V : (P1 B).Opens)
    (g : Spec (.of (Polynomial B)) ⟶ P1 B) [IsOpenImmersion g] (hV : V = g.opensRange)
    (hg : g ≫ P1.π B = Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B))) :
    Smooth (V.ι ≫ P1.π B) := by
  have hC : Smooth (Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    have : Algebra.Smooth B (Polynomial B) := {}
    exact RingHom.smooth_algebraMap.mpr this
  subst hV
  have hr : Set.range g.opensRange.ι = Set.range g := by rw [Scheme.Opens.range_ι]; rfl
  rw [← IsOpenImmersion.isoOfRangeEq_hom_fac g.opensRange.ι g hr, Category.assoc,
    MorphismProperty.cancel_left_of_respectsIso @Smooth, hg]
  exact hC

/-- `ℙ¹_B ⟶ Spec B` is smooth. Registered as an instance. -/
instance smooth_P1_π (B : Type u) [CommRing B] : Smooth (P1.π B) := by
  let U : Fin 2 → (P1 B).Opens := ![(P1.ιU B).opensRange, (P1.ιV B).opensRange]
  refine IsZariskiLocalAtSource.of_iSup_eq_top U ?_ fun j ↦ ?_
  · rw [eq_top_iff]
    intro x _
    rcases P1.mem_range B x with h | h
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨0, h⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨1, h⟩
  · match j with
    | 0 => exact smooth_ι_P1_π_aux (U 0) (P1.ιU B) rfl (P1.ιU_π B)
    | 1 => exact smooth_ι_P1_π_aux (U 1) (P1.ιV B) rfl (P1.ιV_π B)

theorem locallyQuasiFinite_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  have h := HasRingHomProperty.appLE (P := @Etale) f inferInstance U V e
  algebraize [(f.appLE U V e).hom]
  have : Algebra.Etale Γ(Y, U) Γ(X, V) := RingHom.etale_algebraMap.mp h
  exact RingHom.quasiFinite_algebraMap.mpr inferInstance

section Generic

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]
  (B : Type) [CommRing B] [Algebra A B]

omit [IsFinite p] in

theorem isReduced_U'B [Etale p] [IsDomain B] [IsIntegrallyClosed B] : IsReduced (U'B i0 p B) := by
  have : Etale (pB i0 p B) := MorphismProperty.pullback_snd _ _ inferInstance
  have : Smooth (pB i0 p B ≫ jB i0 B ≫ P1.π B) := inferInstance
  exact HigherDirectImage.Curve.isReduced_of_smooth (pB i0 p B ≫ jB i0 B ≫ P1.π B)

variable [IsDomain B] [IsNoetherianRing B]

/-- The compactification is smooth, with étale boundary, over the generic point of `Spec B`. -/
def GenericGood : Prop :=
  (∀ x : XB i0 p B, ((hB i0 p B).base x).asIdeal = ⊥ →
      ∃ V : (XB i0 p B).Opens, x ∈ V ∧ SmoothOfRelativeDimension 1 (V.ι ≫ hB i0 p B)) ∧
    ∃ (Z : Scheme.{0}) (i : Z ⟶ XB i0 p B), IsClosedImmersion i ∧
      Set.range i = (Set.range (toNormB i0 p B))ᶜ ∧
      ∀ z : Z, ((i ≫ hB i0 p B).base z).asIdeal = ⊥ →
        ∃ V : Z.Opens, z ∈ V ∧ Etale (V.ι ≫ i ≫ hB i0 p B)

end Generic

/-- After a radicial extension, the normalized cover is good over the generic point. -/
def RadicialGenericHyp : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] (A : Type) [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
    [IsFinite (i0 ≫ P1.π A)] [Etale (i0 ≫ P1.π A)] {U' : Scheme.{0}}
    (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p] [IsIntegral U'],
    ∃ (a : A) (_ : a ≠ 0) (R : RadicialData K A a), GenericGood i0 p R.A'

end WeilConjectures.TraceFormula.Finiteness


