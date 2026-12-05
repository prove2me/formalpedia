-- Prove2me | Definitions.hex_65.hex_42.Def_WeilConjectures_TraceFormula_CorollaryRqChart
-- name    : WeilConjectures_TraceFormula_CorollaryRqChart
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:42:39.116476+00:00
-- url     : https://prove2.me/theorems/6542852b-5fd0-5e05-a018-b477a4965fea
-- title:
--   Affine charts of a relative projective line
-- statement:
--   Let $T$ be a scheme over a field $K$ and $P^1_W(T)=\mathbb P^1_{\mathbb Z}\times T$ (`P1W T`).
--   - `chartHom U`: the ring map $K\to\Gamma(T,U)$ for an affine open $U$; of finite type when $T$ is locally of finite type over $K$.
--   - `chartLift g`: for $g:\operatorname{Spec}A\to T$, the map $\mathbb P^1_A\to P^1_W(T)$ over $g$, a pullback square (`isPullback_chart`, `isPullback_chart'` after an isomorphism $Y\cong P^1_W(T)$).
--   - A morphism isomorphic to $P^1_W(T)\to T$ is quasi-compact and quasi-separated.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7e.hex_a9.Def_WeilConjectures_TraceFormula_CorollaryModEllPN
import Definitions.hex_99.hex_04.Def_WeilConjectures_TraceFormula_FinitenessNoethMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Affine charts of a relative projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Rq

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ULift.algebra'

section Ring

variable {K : Type} [Field K] {T : Scheme.{0}} (t : T ⟶ Spec (.of K))

/-- The ring map `K → Γ(T, U)` on an affine open `U` of a `K`-scheme. -/
def chartHom (U : T.affineOpens) : K →+* Γ(T, U.1) :=
  (t.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom

lemma chartHom_finiteType [LocallyOfFiniteType t] (U : T.affineOpens) :
    (chartHom t U).FiniteType := by
  have h1 : (t.appLE ⊤ U.1 le_top).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) t ‹_› ⟨⊤, isAffineOpen_top _⟩ U le_top
  have h2 : (Scheme.ΓSpecIso (.of K)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.surjective
  exact h1.comp h2

end Ring

section Square

variable {A : Type} [CommRing A] {T : Scheme.{0}} (g : Spec (.of A) ⟶ T)

/-- The map `ℙ¹_A ⟶ ℙ¹ × T` over `g : Spec A ⟶ T`. -/
def chartLift : P1 A ⟶ P1W T :=
  pullback.lift (P1.bcMap (ULift.{0} ℤ) A) (P1.π A ≫ g) (SZ_hom_ext _ _)

@[reassoc (attr := simp)]
lemma chartLift_q : chartLift g ≫ P1W.q T = P1.bcMap (ULift.{0} ℤ) A := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma chartLift_π : chartLift g ≫ P1W.π T = P1.π A ≫ g := pullback.lift_snd _ _ _

lemma isPullback_chart : IsPullback (chartLift g) (P1.π A) (P1W.π T) g := by
  have hb := P1.isPullback_bcMap (ULift.{0} ℤ) A
  rw [← chartLift_q g, SZ_hom_ext (Spec.map _) (g ≫ toSZ T)] at hb
  exact IsPullback.of_right hb (chartLift_π g) (P1W.isPullback T)

variable {Y : Scheme.{0}} {f : Y ⟶ T} (e : Y ≅ P1W T) (he : e.hom ≫ P1W.π T = f)

include he in

lemma isPullback_chart' : IsPullback (chartLift g ≫ e.inv) (P1.π A) f g := by
  refine (isPullback_chart g).of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp [← he]
  · simp

include he in
lemma quasiCompact_of_iso : QuasiCompact f := he ▸ inferInstance

include he in
lemma quasiSeparated_of_iso : QuasiSeparated f := he ▸ inferInstance

variable [Etale g]

end Square

end WeilConjectures.TraceFormula.Rq


