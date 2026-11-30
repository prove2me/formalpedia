-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_898c551a6d79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:39:39.672628+00:00
-- url     : https://prove2.me/submissions/69b2e3fe-4137-4e1a-857a-4f8f11d5ad83

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
import Theorems.hex_76.hex_35.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_hom_of_le_9c718960a0ca
import Theorems.hex_68.hex_84.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_of_coord_a46bdd1e29d1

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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (U : Chart s) (T : Thick (dp0 R) s) (h : ⊤ ≤ T.x ⁻¹ᵁ U.1.1) : Nonempty (bas s U.1 ⟶ T) := by
  obtain ⟨-, d, t, ht⟩ := U.2
  obtain ⟨f, hf⟩ := exists_hom_of_le (s := s) U.1 T.x h
  choose z hz using fun k ↦ T.surj (f (t (MvPolynomial.X k)))
  exact ⟨(exists_lift_of_coord U.1 t ht T f hf z hz).choose⟩
end FubiniStudyChowHeightFormula₂.Adr
