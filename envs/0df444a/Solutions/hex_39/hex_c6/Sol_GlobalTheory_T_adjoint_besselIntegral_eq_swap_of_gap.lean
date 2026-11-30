-- Prove2me | solution 1 for GlobalTheory.T.adjoint_besselIntegral_eq_swap_of_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:46:05.500136+00:00
-- url     : https://prove2.me/submissions/957d3966-d1e2-495e-b713-c8cda68d5460

import Mathlib
import Definitions.hex_5c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapNormIdentity
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_2d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapNormIdentityStatement
import Theorems.hex_e9.hex_cb.Thm_GlobalTheory_BesselAdjoint_adjoint_be


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hyps → ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (h : ℝ) (R : Rep k r) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (u : ℕ → ℝ) (μW μN μG νq : Measure (Formalism.QuantumDeterminants.Mt k r)), R.IsDS ε mu → Formalism.QuantumDeterminants.GapAtLeast ε mu h → GapOK k r h → SideG k r z π u μW μN μG νq → ∀ v ∈ R.TK, ∀ w ∈ R.TK, ContinuousLinearMap.adjoint (be z Formalism.QuantumDeterminants.cStd π R.σ μW μN w v) = be z Formalism.QuantumDeterminants.cStd π R.σ μW μN v w := by
  first | exact @GlobalTheory.BesselAdjoint.adjoint_be | exact GlobalTheory.BesselAdjoint.adjoint_be | (intros; apply GlobalTheory.BesselAdjoint.adjoint_be <;> assumption)
end _root_.GlobalTheory.T
