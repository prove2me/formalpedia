-- Prove2me | solution 1 for GlobalTheory.BijPointsIso.isIso_of_bijective_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:43:54.893868+00:00
-- url     : https://prove2.me/submissions/3a64700f-4eb9-45cb-be2e-5e76264d8ecb

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfBijectiveGeomPointsSmoothProjCharZero
import Theorems.hex_71.hex_ce.Thm_GlobalTheory_BijPointsIso_universallyInjective_of_injective_algClosed
import Theorems.hex_6c.hex_54.Thm_GlobalTheory_BijPointsIso_surjective_of_surjective_algClosed
import Theorems.hex_1d.hex_46.Thm_GlobalTheory_BijPointsIso_isIso_stalkMap_genericPoint
import Theorems.hex_d5.hex_ef.Thm_GlobalTheory_BijPointsIso_charZero_residueField
import Theorems.hex_01.hex_0f.Thm_GlobalTheory_ProjVar_Var_isNormalScheme
import Theorems.hex_5c.hex_91.Thm_GlobalTheory_isIso_of_isProper_of_quasiFinite_of_isIso_stalkMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjVar
open GlobalTheory GlobalTheory.BijPointsIso
namespace GlobalTheory.BijPointsIso
theorem _root_.solution : ∀ (F : Type) [Field F] [CharZero F] (Y₁ Y₂ : Var F)
    (h : Y₁.X ⟶ Y₂.X), h ≫ Y₂.str = Y₁.str →
      (∀ (K : Type) [Field K] [IsAlgClosed K], Function.Bijective (fun p : Sp K ⟶ Y₁.X => p ≫ h)) →
        IsIso h := by
  intro F _ _ Y₁ Y₂ h hc hb
  have : UniversallyInjective h :=
    universallyInjective_of_injective_algClosed h fun K _ _ ↦ (hb K).1
  have : IsProper (h ≫ Y₂.str) := hc ▸ inferInstance
  have : IsProper h := IsProper.of_comp h Y₂.str
  have hs : Function.Surjective h := surjective_of_surjective_algClosed h fun K _ _ ↦ (hb K).2
  have : IsDominant h := ⟨hs.denseRange⟩
  have := isIso_stalkMap_genericPoint h (charZero_residueField Y₂ _)
  have hN := Y₂.isNormalScheme
  exact GlobalTheory.isIso_of_isProper_of_quasiFinite_of_isIso_stalkMap h hN.isIntegrallyClosed_stalk
end GlobalTheory.BijPointsIso
