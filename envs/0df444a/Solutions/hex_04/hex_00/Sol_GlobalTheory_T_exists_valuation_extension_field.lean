-- Prove2me | solution 1 for GlobalTheory.T.exists_valuation_extension_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:07.320571+00:00
-- url     : https://prove2.me/submissions/3c099db2-73bb-4231-b667-b1103d51c00b

import Mathlib
import Definitions.hex_f1.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationExtensionField
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationExtensionFieldStatement
import Theorems.hex_61.hex_2d.Thm_GlobalTheory_PlaceExt_exists_extend_compatible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompHt GlobalTheory.AllWt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F F' : IntermediateField ℚ ℂ) (hle : F ≤ F'), FiniteDimensional ℚ F' → ∀ (W : ValuationSubring ℂ) (K : Type) [Field K] [IsAlgClosed K] (O : ValuationSubring K) (g : F →+* K), (∀ x : F, (x : ℂ) ∈ W ↔ g x ∈ O) → ∃ g' : F' →+* K, (∀ x : F, g' (IntermediateField.inclusion hle x) = g x) ∧ ∀ x : F', (x : ℂ) ∈ W → g' x ∈ O := by
  first | exact @GlobalTheory.PlaceExt.exists_extend_compatible | exact GlobalTheory.PlaceExt.exists_extend_compatible | (intros; apply GlobalTheory.PlaceExt.exists_extend_compatible <;> assumption)
end _root_.GlobalTheory.T
