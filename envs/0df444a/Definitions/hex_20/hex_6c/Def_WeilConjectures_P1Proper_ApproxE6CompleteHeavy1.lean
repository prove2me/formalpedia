-- Prove2me | Definitions.hex_20.hex_6c.Def_WeilConjectures_P1Proper_ApproxE6CompleteHeavy1
-- name    : WeilConjectures_P1Proper_ApproxE6CompleteHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:44.658035+00:00
-- url     : https://prove2.me/theorems/206c0b3e-beb7-5655-a9ff-db7d8668d765
-- title:
--   The complete case holds for noetherian local rings
-- statement:
--   The file proves `CompleteCaseHyp A` for every noetherian local ring $A$: finite étale covers of the closed fibre of a proper $X$ over $A$ extend to $X\times_A\hat A$.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, complete Noetherian case, p. 19. Stacks Project, chapter Cohomology of Schemes (chapter PDF compiled 2026-07-14), Lemma 28.2 (tag 09ZT), p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a7.hex_97.Def_WeilConjectures_ArtinApprox_AlgPSCompletion
import Definitions.hex_0d.hex_20.Def_WeilConjectures_ArtinApprox_ChainRule
import Definitions.hex_d0.hex_9f.Def_WeilConjectures_ArtinApprox_Induction
import Definitions.hex_0f.hex_fc.Def_WeilConjectures_ArtinApprox_Lemma512
import Definitions.hex_03.hex_1c.Def_WeilConjectures_ArtinApprox_Lemma512Generic
import Definitions.hex_84.hex_50.Def_WeilConjectures_ArtinApprox_Lemma512Restrict
import Definitions.hex_f0.hex_d6.Def_WeilConjectures_ArtinApprox_PolyCoeffs
import Definitions.hex_05.hex_5e.Def_WeilConjectures_ArtinApprox_ReductionMain
import Definitions.hex_63.hex_76.Def_WeilConjectures_ArtinApprox_ReductionPoint
import Definitions.hex_d4.hex_4e.Def_WeilConjectures_ArtinApprox_Tougeron
import Definitions.hex_6b.hex_9d.Def_WeilConjectures_P1Proper_ApproxE6
import Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers
import Definitions.hex_d4.hex_20.Def_WeilConjectures_P1Proper_LimitDescent
import Definitions.hex_fe.hex_ea.Def_WeilConjectures_Etale_AdicCompletionFlatHeavy
import Definitions.hex_59.hex_4b.Def_WeilConjectures_P1Proper_CompleteEssSurjHeavy
import Definitions.hex_e9.hex_f7.Def_WeilConjectures_P1Proper_ApproxE6Complete

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The complete case holds for noetherian local rings -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.ApproxE6

open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith WeilConjectures.P1Proper.LimitDescent WeilConjectures.ArtinApprox

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]

section Complete

theorem completeCaseHyp_of_isNoetherianRing (A : Type) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] : CompleteCaseHyp A := by
  intro X f hf U₀ q₀ hq₀f hq₀e
  have hfg : (maximalIdeal A).FG := IsNoetherian.noetherian _
  have : IsNoetherianRing (AdicCompletion (maximalIdeal A) A) :=
    WeilConjectures.Etale.HenselNoeth.isNoetherianRing_adicCompletion _ hfg
  have : IsAdicComplete ((maximalIdeal A).map (algebraMap A (AdicCompletion (maximalIdeal A) A)))
      (AdicCompletion (maximalIdeal A) A) := AdicCompletion.isAdicComplete_self _ hfg
  set f' := pullback.snd f (ιhat A)
  set Î := (maximalIdeal A).map (algebraMap A (AdicCompletion (maximalIdeal A) A))

  let eφ := (quotEquivResidue A).toCommRingCatIso
  have hev : Spec.map (CommRingCat.ofHom (evκ A)) =
      Spec.map eφ.hom ≫ truncSpec (AdicCompletion (maximalIdeal A) A) Î 0 := by
    rw [truncSpec, ← Spec.map_comp, ← quotEquivResidue_comp]
    rfl
  have sqF : IsPullback (fibreToHat f) (pullback.snd f (ικ A) ≫ Spec.map eφ.hom) f'
      (truncSpec (AdicCompletion (maximalIdeal A) A) Î 0) :=
    (isPullback_fibreToHat f).of_iso (Iso.refl _) (Iso.refl _) (Scheme.Spec.mapIso eφ.op)
      (Iso.refl _) (by simp) (by simp) (by simp [f']) (by simpa using hev)
  have : IsProper f' := MorphismProperty.pullback_snd _ _ hf
  obtain ⟨U, G, hG, hGe, e, he⟩ := exists_finiteEtale_of_complete
    (AdicCompletion (maximalIdeal A) A) Î f' U₀ (q₀ ≫ sqF.isoPullback.hom)
  refine ⟨U, G, e.inv ≫ pullback.fst G _, hG, hGe, ?_⟩
  refine (IsPullback.of_hasPullback G (pullback.fst f' _)).of_iso e (Iso.refl _)
    sqF.isoPullback.symm (Iso.refl _) (by simp) ?_ (by simp) (by simp)
  rw [Iso.symm_hom, ← he]
  simp

end Complete

end WeilConjectures.P1Proper.ApproxE6


