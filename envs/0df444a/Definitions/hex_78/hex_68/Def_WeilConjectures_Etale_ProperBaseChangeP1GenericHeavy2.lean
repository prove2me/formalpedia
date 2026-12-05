-- Prove2me | Definitions.hex_78.hex_68.Def_WeilConjectures_Etale_ProperBaseChangeP1GenericHeavy2
-- name    : WeilConjectures_Etale_ProperBaseChangeP1GenericHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:21.676581+00:00
-- url     : https://prove2.me/theorems/7868fae8-392d-5f69-8a32-2f6c826c4992
-- title:
--   Bijectivity on global sections for finite pushforwards and embeddable sheaves
-- statement:
--   Assume `OpenNbhdTotal i` and `LCRestrictionBijective i`. Then the unit map $F(X)\to(i^{*}F)(Z)$ on global sections is bijective for $\pi_*\underline M$ with $\pi$ finite (`bijective_unitTopX_pushforward_const`), for every sheaf embedding into finite pushforwards (`bijective_unitTopX_of_embeds`), and, for $Z$ quasi-compact quasi-separated, for filtered colimits of such sheaves (`bijective_unitTopX_of_isColimitOfEmbeddable`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.1 (tag 0A0B): for $f:X\to\operatorname{Spec}A$ proper over a henselian pair, $\Gamma(X,F)=\Gamma(X\times_A A/I,F|)$, p. 181. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_04.hex_b4.Thm_WeilConjectures_Etale_ProperBaseChangeP1_bijective_unitTopX_pushforward_LC_of_isPullback
import Theorems.hex_dd.hex_55.Thm_WeilConjectures_Etale_ProperBaseChangeP1_surjective_unitTopX_of_mono
import Definitions.hex_f6.hex_f4.Def_WeilConjectures_Etale_ProperBaseChangeP1GenericHeavy1

attribute [local instance] WeilConjectures.Etale.ProperBaseChangeP1.hasFiniteBiproducts_sheafX

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Bijectivity on global sections for finite pushforwards and embeddable sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

theorem bijective_unitTopX_pushforward_const (hZ : OpenNbhdTotal i)
    (hLC : LCRestrictionBijective i) {Y : Scheme.{u}} (π : Y ⟶ X) [IsFinite π]
    (M : Ab.{u + 1}) :
    Function.Bijective (unitTopX i ((smallEtalePushforward π).obj (const Y M))) :=
  ⟨injective_unitTopX i hZ _, WeilConjectures.Etale.ProperBaseChangeP1.surjective_unitTopX_of_mono i hZ
    ((smallEtalePushforward π).map (LocConstU.phiLC M))
    (WeilConjectures.Etale.ProperBaseChangeP1.bijective_unitTopX_pushforward_LC_of_isPullback i M π
      (IsPullback.of_hasPullback π i) (hLC Y π inferInstance M)).2⟩

attribute [instance] FinDatum.isFinite

theorem bijective_unitTopX_of_embeds (hZ : OpenNbhdTotal i) (hLC : LCRestrictionBijective i)
    {F : SmallEtaleAbelianSheaf X} (hF : EmbedsFin F) : Function.Bijective (unitTopX i F) := by
  obtain ⟨n, d, φ, hφ⟩ := hF
  refine ⟨injective_unitTopX i hZ F, WeilConjectures.Etale.ProperBaseChangeP1.surjective_unitTopX_of_mono i hZ φ ?_⟩
  exact surjective_unitTopX_biproduct i _ fun l ↦
    (bijective_unitTopX_pushforward_const i hZ hLC (d l).f (d l).M).2

theorem bijective_unitTopX_of_isColimitOfEmbeddable [CompactSpace Z] [QuasiSeparatedSpace Z]
    (hZ : OpenNbhdTotal i) (hLC : LCRestrictionBijective i) {F : SmallEtaleAbelianSheaf X}
    (hF : IsColimitOfEmbeddableX F) : Function.Bijective (unitTopX i F) := by
  obtain ⟨K, _, _, D, c, ⟨hc⟩, ⟨e⟩, hD⟩ := hF
  refine ⟨injective_unitTopX i hZ F, WeilConjectures.Etale.ProperBaseChangeP1.surjective_unitTopX_of_mono i hZ e.inv ?_⟩
  exact surjective_unitTopX_of_isColimitL i D c hc fun k ↦
    (bijective_unitTopX_of_embeds i hZ hLC (hD k)).2

end WeilConjectures.Etale.ProperBaseChangeP1


