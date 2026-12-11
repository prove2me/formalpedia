-- Prove2me | solution 1 for GlobalTheory.T.essFiniteType_of_localization_finiteType_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T05:02:20.451757+00:00
-- url     : https://prove2.me/submissions/1c4b33d3-9d63-4730-845b-82f1c7b9afcb

import Mathlib
import Definitions.hex_7a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeOfLocalizationFiniteTypeComplex
import Mathlib
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_3a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeOfLocalizationFiniteTypeComplexStatement
import Theorems.hex_e0.hex_44.Thm_GlobalTheory_EssFiniteDescent_essFiniteType_of_eq_div
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (c : ℂ →+* K) (R : Subring K) (hcR : ∀ a, c a ∈ R) (E : ValuationSubring K) (hcE : ∀ a, c a ∈ E), R ≤ E.toSubring → (c.codRestrict R hcR).FiniteType → (∀ e ∈ E, ∃ a ∈ R, ∃ s ∈ R, s⁻¹ ∈ E ∧ e = a / s) → (c.codRestrict E hcE).EssFiniteType := by
  first | exact @GlobalTheory.EssFiniteDescent.essFiniteType_of_eq_div | exact GlobalTheory.EssFiniteDescent.essFiniteType_of_eq_div | (intros; apply GlobalTheory.EssFiniteDescent.essFiniteType_of_eq_div <;> assumption)
end _root_.GlobalTheory.T
