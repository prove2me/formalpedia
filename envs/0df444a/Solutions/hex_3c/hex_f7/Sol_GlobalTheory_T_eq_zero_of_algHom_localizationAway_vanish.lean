-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_algHom_localizationAway_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:20:49.929795+00:00
-- url     : https://prove2.me/submissions/ccc203af-b6d4-4184-9311-80a8ca9c05b7

import Mathlib
import Definitions.hex_8b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgHomLocalizationAwayVanish
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_68.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgHomLocalizationAwayVanishStatement
import Theorems.hex_c7.hex_37.Thm_GlobalTheory_points_separate_localization_away


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K C : Type) [CommRing R] [Field K] [Algebra R K] [CommRing C] [Algebra R C], (∀ a : C, (∀ ψ : C →ₐ[R] K, ψ a = 0) → a = 0) → ∀ (e : C) (y : Localization.Away e), (∀ χ : Localization.Away e →ₐ[R] K, χ y = 0) → y = 0 := by
  first | exact @GlobalTheory.points_separate_localization_away | exact GlobalTheory.points_separate_localization_away | (intros; apply GlobalTheory.points_separate_localization_away <;> assumption)
end _root_.GlobalTheory.T
