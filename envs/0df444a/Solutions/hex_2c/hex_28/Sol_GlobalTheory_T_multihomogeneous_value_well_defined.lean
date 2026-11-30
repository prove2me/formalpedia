-- Prove2me | solution 1 for GlobalTheory.T.multihomogeneous_value_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:30:14.521125+00:00
-- url     : https://prove2.me/submissions/c2f31d6e-4091-4563-8216-82cd725d905b

import Mathlib
import Definitions.hex_53.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultihomogeneousValueWellDefined
import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_b0.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultihomogeneousValueWellDefinedStatement
import Theorems.hex_33.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_Small_hasVal_read_of_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (𝕜 : Type) [Field 𝕜] (a : K → ℤ) (s : Ω) (z : (Σ k, ι k) → 𝕜) (w : 𝕜), z ∈ ptsOver 𝕜 (mCoordIdeal y) → HasVal y a s z w → (∀ (dg dh : K → ℕ) (g h : MRing ι), IsMultiHomog g dg → IsMultiHomog h dh → (∀ k, (dg k : ℤ) = dh k + a k) → aeval y g = s * aeval y h → aeval z g = w * aeval z h) ∧ ∀ w', HasVal y a s z w' → w' = w := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Small.hasVal_read_of_rep | exact GlobalTheory.CompanionTheory.Ar.Small.hasVal_read_of_rep | (intros; apply GlobalTheory.CompanionTheory.Ar.Small.hasVal_read_of_rep <;> assumption)
end _root_.GlobalTheory.T
