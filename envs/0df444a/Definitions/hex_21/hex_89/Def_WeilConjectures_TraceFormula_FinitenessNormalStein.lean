-- Prove2me | Definitions.hex_21.hex_89.Def_WeilConjectures_TraceFormula_FinitenessNormalStein
-- name    : WeilConjectures_TraceFormula_FinitenessNormalStein
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:39:53.59045+00:00
-- url     : https://prove2.me/theorems/21891292-047e-5058-b9b9-b218201417aa
-- title:
--   Smoothness and connectedness facts for the Stein factorization
-- statement:
--   If $f\circ g$ is smooth with $g$ étale then $f$ is smooth; smooth morphisms are geometrically reduced; for $f$ proper and smooth over a domain $S$ with $\Gamma(X,\mathcal O)=S$, the generic fibre is geometrically connected (`geometricallyConnected_generic`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_87.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalHyp
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_7c.hex_dc.Thm_AlgebraicGeometry_geometricallyIrreducible_iff_bijective_appTop_of_isProper_of_smooth
import Theorems.hex_77.hex_46.Thm_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat
import Theorems.hex_a6.hex_0d.Thm_AlgebraicGeometry_isReduced_of_smooth_of_field

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Smoothness and connectedness facts for the Stein factorization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

theorem smooth_of_comp_etale {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) [Smooth (f ≫ g)]
    [Etale g] : Smooth f := by
  have hP := pullback_lift_diagonal_isPullback f g
  have : IsOpenImmersion (pullback.lift (𝟙 X) f (by simp) : X ⟶ pullback (f ≫ g) g) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hP inferInstance
  have : Smooth (pullback.snd (f ≫ g) g) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback (f ≫ g) g)
      inferInstance
  have h : Smooth (pullback.lift (𝟙 X) f (by simp) ≫ pullback.snd (f ≫ g) g) := inferInstance
  rwa [pullback.lift_snd] at h

theorem geometricallyReduced_of_smooth {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] :
    GeometricallyReduced f := by
  refine ⟨fun K _ y Z fst snd hP ↦ ?_⟩
  have : Smooth snd := MorphismProperty.of_isPullback (P := @Smooth) hP inferInstance
  exact isReduced_of_smooth_of_field snd

theorem geometricallyConnected_generic {X : Scheme.{0}} (S : Type) [CommRing S] [IsDomain S]
    (f : X ⟶ Spec (.of S)) [IsProper f] [Smooth f]
    (hiso : IsIso ((Scheme.ΓSpecIso (.of S)).inv ≫ f.appTop)) (L : Type) [Field L] [Algebra S L]
    [IsFractionRing S L] :
    GeometricallyConnected (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S L)))) := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : Module.Flat S L := IsLocalization.flat L (nonZeroDivisors S)
  have hPO := isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat f L
  have : IsIso ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S L)))).appTop) :=
    hPO.isIso_inl_of_isIso hiso
  have hbij : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S L)))).appTop).hom :=
    ConcreteCategory.bijective_of_isIso _
  have : Nonempty ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap S L))) : Scheme.{0}) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hs : Subsingleton L := hbij.1.subsingleton
    exact (not_subsingleton L) hs
  have : GeometricallyIrreducible
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S L)))) :=
    (geometricallyIrreducible_iff_bijective_appTop_of_isProper_of_smooth _).mpr hbij
  exact GeometricallyIrreducible.geometricallyConnected _

end WeilConjectures.TraceFormula.Finiteness


