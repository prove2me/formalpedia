-- Prove2me | solution 1 for GlobalTheory.T.complexUniformisation_exp_unique_full_level_marking
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:03:33.506182+00:00
-- url     : https://prove2.me/submissions/9b691535-b2a9-4c94-9f72-3195852a01f7

import Mathlib
import Definitions.hex_ec.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationExpUniqueFullLevelMarking
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationExpUniqueFullLevelMarkingStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_5d.hex_aa.Thm_GlobalTheory_PELU_unifAt_exp_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [Ring O] (bar : O → O) (g : ℕ) (ρ : O →+* Matrix (Fin g) (Fin g) ℂ) (R : Type) [CommRing R] (σ : R →+* ℂ) (Λ : Type) (F : Fam R O Λ g) (N : ℕ) (D' : PLat O bar) (t : Λ → D'.La) P (y : Sp ℂ ⟶ F.X) e e', 3 ≤ N → FullMark N D' t → UnifAt F σ ρ N D' t P y e → UnifAt F σ ρ N D' t P y e' → e = e' := by
  first | exact @GlobalTheory.PELU.unifAt_exp_unique | exact GlobalTheory.PELU.unifAt_exp_unique | (intros; apply GlobalTheory.PELU.unifAt_exp_unique <;> assumption)
end _root_.GlobalTheory.T
