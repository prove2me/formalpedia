-- Prove2me | Definitions.hex_c9.hex_de.Def_WeilConjectures_Etale_FrobeniusRelative
-- name    : WeilConjectures_Etale_FrobeniusRelative
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:14:24.187168+00:00
-- url     : https://prove2.me/theorems/c9de6a9d-9745-599e-9dce-4dde468f1f45
-- title:
--   Absolute Frobenius as relative Frobenius followed by the base twist
-- statement:
--   For $X$ over a perfect field $k$ of characteristic $p$, the $p^m$-power map of $X$ (`primePower`, acting on sections by $a\mapsto a^{p^m}$) factors as the relative Frobenius followed by the base change of the Frobenius of $k$. If $X\to\operatorname{Spec}k$ is smooth of relative dimension $n$, the relative Frobenius is finite, flat and surjective of degree $p^{mn}$ (`primeFrob_finite_flat_rank`).
-- source:
--   Stacks Project, Tags 0CCD and 0CCF (relative Frobenius); SGA 5, Exp. XV; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations
import Definitions.hex_09.hex_cf.Def_FiniteFields_FiniteField_ExtensionComplement
import Definitions.hex_38.hex_15.Def_FiniteFields_FiniteField_Frobenius
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius
import Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Theorems.hex_47.hex_fc.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_finrank_eq_pow_of_isPullback_frobenius
import Theorems.hex_46.hex_f5.Thm_AlgebraicGeometry_Smooth_isFinite_and_flat_and_surjective_of_isPullback_frobenius

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Absolute Frobenius as relative Frobenius followed by the base twist -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Schemes
open private FiniteFields.Schemes.qPowerFrobenius_app from Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius

namespace WeilConjectures.Etale.Frobenius

set_option backward.isDefEq.respectTransparency.types false

variable (p : ℕ) [Fact p.Prime]

abbrev primeStructure {X : Scheme.{0}} {k : Type} [Field k] [CharP k p]
    (f : X ⟶ Spec (.of k)) : X ⟶ Spec (.of (ZMod p)) :=
  f ≫ Spec.map (CommRingCat.ofHom (ZMod.castHom (dvd_refl p) k))

abbrev primePower {X : Scheme.{0}} (s : X ⟶ Spec (.of (ZMod p))) (m : ℕ) : X ⟶ X :=
  qPowerFrobenius p (Over.mk s) m

theorem primePower_app {X : Scheme.{0}} (s : X ⟶ Spec (.of (ZMod p))) (m : ℕ)
    (U : X.Opens) (a : Γ(X, U)) : (primePower p s m).app U a = a ^ (p ^ m) := by
  rw [FiniteFields.Schemes.qPowerFrobenius_app, Nat.card_zmod]

private theorem primeFrob_spec (B : Type) [CommRing B] [CharP B p]
    (s : Spec (.of B) ⟶ Spec (.of (ZMod p))) :
    primePower p s 1 = Spec.map (CommRingCat.ofHom (frobenius B p)) := by
  apply ext_to_Spec
  change (Scheme.ΓSpecIso (.of B)).inv ≫ (primePower p s 1).appTop =
    (Scheme.ΓSpecIso (.of B)).inv ≫ (Spec.map (CommRingCat.ofHom (frobenius B p))).appTop
  rw [← Scheme.ΓSpecIso_inv_naturality]
  ext b
  change (primePower p s 1).app ⊤ ((Scheme.ΓSpecIso (.of B)).inv b) =
    (Scheme.ΓSpecIso (.of B)).inv (b ^ p)
  rw [primePower_app, pow_one, map_pow]

private theorem primeFrob_natural {X : Scheme.{0}}
    (s : X ⟶ Spec (.of (ZMod p))) (B : Type) [CommRing B] [CharP B p]
    (x : Spec (.of B) ⟶ X) :
    x ≫ primePower p s 1 = Spec.map (CommRingCat.ofHom (frobenius B p)) ≫ x := by
  let a : Over.mk (x ≫ s) ⟶ Over.mk s := Over.homMk x rfl
  have h := congrArg CommaMorphism.left (qPowerFrobenius_naturality p a 1)
  change primePower p (x ≫ s) 1 ≫ x = x ≫ primePower p s 1 at h
  rw [primeFrob_spec] at h
  exact h.symm

private theorem primeFrob_over {k : Type} [Field k] [CharP k p] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) :
    primePower p (primeStructure p f) 1 ≫ f =
      f ≫ Spec.map (CommRingCat.ofHom (frobenius k p)) := by
  apply ext_to_Spec
  change (Scheme.ΓSpecIso (.of k)).inv ≫ (primePower p (primeStructure p f) 1 ≫ f).appTop =
    (Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ Spec.map (CommRingCat.ofHom (frobenius k p))).appTop
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  ext a
  change (primePower p (primeStructure p f) 1).app ⊤ (f.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) =
    f.appTop ((Scheme.ΓSpecIso (.of k)).inv (a ^ p))
  rw [primePower_app, pow_one, map_pow, map_pow]

theorem primeFrob_finite_flat_rank {k : Type} [Field k] [PerfectField k] [CharP k p]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n f] :
    IsFinite (primePower p (primeStructure p f) 1) ∧
      Flat (primePower p (primeStructure p f) 1) ∧
      ∀ x : X, (primePower p (primeStructure p f) 1).finrank x = p ^ n := by
  let fr := Spec.map (CommRingCat.ofHom (frobenius k p))
  let pr := pullback.fst f fr
  let f' := pullback.snd f fr
  let F := pullback.lift (primePower p (primeStructure p f) 1) f (primeFrob_over p f)
  have hp : F ≫ pr = primePower p (primeStructure p f) 1 := pullback.lift_fst _ _ _
  have hb : F ≫ f' = f := pullback.lift_snd _ _ _
  have hFrob (B : Type) [CommRing B] [CharP B p] (x : Spec (.of B) ⟶ X) :
      x ≫ F ≫ pr = Spec.map (CommRingCat.ofHom (frobenius B p)) ≫ x := by
    rw [hp]
    exact primeFrob_natural p (primeStructure p f) B x
  letI : IsIso fr := AlgebraicGeometry.isIso_SpecMap_iff.mpr
    (frobeniusEquiv k p).bijective
  letI : IsIso pr := inferInstanceAs (IsIso (pullback.fst f fr))
  haveI : Smooth f := SmoothOfRelativeDimension.smooth n f
  obtain ⟨hfin, hflat, _, _⟩ :=
    Smooth.isFinite_and_flat_and_surjective_of_isPullback_frobenius
      k p f f' pr (.of_hasPullback f fr) F hb hFrob
  have hr := SmoothOfRelativeDimension.finrank_eq_pow_of_isPullback_frobenius
    k p f f' n pr (.of_hasPullback f fr) F hb hFrob
  letI := hfin
  letI := hflat
  rw [← hp]
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  let y := inv pr x
  have hy : pr y = x := by
    change pr (inv pr x) = x
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  have square : IsPullback (𝟙 X) F (F ≫ pr) pr := .of_horiz_isIso ⟨by simp⟩
  rw [← hy, ← Scheme.Hom.finrank_of_isPullback _ _ _ _ square]
  exact hr y

end WeilConjectures.Etale.Frobenius


