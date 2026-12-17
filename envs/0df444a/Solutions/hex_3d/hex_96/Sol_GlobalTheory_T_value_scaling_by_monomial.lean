-- Prove2me | solution 1 for GlobalTheory.T.value_scaling_by_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:57:02.207663+00:00
-- url     : https://prove2.me/submissions/cc88137f-0148-4dac-8eb2-50e59b4880ca

import Mathlib
import Definitions.hex_6a.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueScalingByMonomial
import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_86.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemPtsOverOfMemMcPts
import Definitions.hex_e6.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneMemChartLatNm
import Definitions.hex_16.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueScalingByMonomialStatement
import Theorems.hex_08.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_ChartTwist_hasVal_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] (y : (Σ k, J k) → Ω) (L : Type) [Field L] (z : (Σ k, J k) → L) (a : K → ℤ) (s : Ω) (w : L), Small.HasVal y (0 : K → ℤ) s z w → w ≠ 0 → ∀ c : (k : K) → J k, (∀ k, y ⟨k, c k⟩ ≠ 0) → (∀ k, z ⟨k, c k⟩ ≠ 0) → ∃ v : L, v ≠ 0 ∧ Small.HasVal y a (s * ∏ k, y ⟨k, c k⟩ ^ a k) z v := by
  first | exact @GlobalTheory.CompanionTheory.Ar.ChartTwist.hasVal_twist | exact GlobalTheory.CompanionTheory.Ar.ChartTwist.hasVal_twist | (intros; apply GlobalTheory.CompanionTheory.Ar.ChartTwist.hasVal_twist <;> assumption)
end _root_.GlobalTheory.T
