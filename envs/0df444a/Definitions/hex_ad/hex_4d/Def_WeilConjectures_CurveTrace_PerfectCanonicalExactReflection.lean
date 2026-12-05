-- Prove2me | Definitions.hex_ad.hex_4d.Def_WeilConjectures_CurveTrace_PerfectCanonicalExactReflection
-- name    : WeilConjectures_CurveTrace_PerfectCanonicalExactReflection
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:49.78073+00:00
-- url     : https://prove2.me/theorems/ad4d672c-d8b7-518a-a247-33ed2d6a0d79
-- title:
--   Exactness of étale sheaves is detected at canonical points
-- statement:
--   The functor to the family of stalks at the canonical geometric points (one per point of $X$, via a separable closure of the residue field) is faithful (instance), and a short complex of sheaves is exact, resp. short exact, if it is so at every canonical point.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 29.10 (tag 03PU): a complex of abelian sheaves on the étale site is exact iff it is exact on all stalks at geometric points, p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exactness of étale sheaves is detected at canonical points -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0})

/-- Taking stalks at all canonical geometric points is faithful. Registered as an instance. -/
instance fibres_faithful : (fibres X).Faithful where
  map_injective {F G} f g h := by
    apply (cancel_mono ((unit X).app G)).1
    change (𝟭 (SmallEtaleAbelianSheaf X)).map f ≫ (unit X).app G =
      (𝟭 (SmallEtaleAbelianSheaf X)).map g ≫ (unit X).app G
    rw [(unit X).naturality f, (unit X).naturality g]
    congr 1
    apply Pi.hom_ext
    intro x
    have hx : (sf (point X x)).map f = (sf (point X x)).map g :=
      congrArg (fun α => α.app ⟨x⟩) h
    simp [step, component, hx]

theorem exact_of_canonical_fibres (S : ShortComplex (SmallEtaleAbelianSheaf X))
    (h : ∀ x : X, (S.map (sf (point X x))).Exact) : S.Exact := by
  apply (S.exact_map_iff_of_faithful (fibres X)).1
  rw [ShortComplex.exact_iff_isZero_homology]
  apply (Functor.isZero_iff _).2
  rintro ⟨x⟩
  let E := (evaluation (Discrete X) Ab.{1}).obj ⟨x⟩
  have hz : IsZero ((S.map (sf (point X x))).homology) :=
    (ShortComplex.exact_iff_isZero_homology _).1 (h x)
  exact hz.of_iso ((S.map (fibres X)).mapHomologyIso E).symm

theorem shortExact_of_canonical_fibres (S : ShortComplex (SmallEtaleAbelianSheaf X))
    (h : ∀ x : X, (S.map (sf (point X x))).ShortExact) : S.ShortExact := by
  apply ShortComplex.ShortExact.mk' (exact_of_canonical_fibres X S (fun x => (h x).exact))
  · let (x : Discrete X) : Mono (((fibres X).map S.f).app x) := (h x.as).mono_f
    let : Mono ((fibres X).map S.f) := NatTrans.mono_of_mono_app _
    exact Functor.mono_of_mono_map (fibres X) inferInstance
  · let (x : Discrete X) : Epi (((fibres X).map S.g).app x) := (h x.as).epi_g
    let : Epi ((fibres X).map S.g) := NatTrans.epi_of_epi_app _
    exact Functor.epi_of_epi_map (fibres X) inferInstance

end WeilConjectures.CurveTrace.Godement


