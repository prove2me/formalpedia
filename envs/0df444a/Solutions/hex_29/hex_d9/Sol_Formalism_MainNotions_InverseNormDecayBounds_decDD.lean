-- Prove2me | solution 1 for Formalism.MainNotions.InverseNormDecayBounds.decDD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:17:21.024437+00:00
-- url     : https://prove2.me/submissions/ea533c0f-f3b8-4016-b77a-b104d715aff8

import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_65.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec
import Theorems.hex_fe.hex_4c.Thm_Formalism_MainNotions_InverseNormDecayBounds_decBd_zero_right
import Theorems.hex_75.hex_79.Thm_Formalism_MainNotions_InverseNormDecayBounds_decBd_zero_left
import Theorems.hex_c8.hex_91.Thm_Formalism_MainNotions_InverseNormDecayBounds_decBd_add_right
import Theorems.hex_14.hex_9d.Thm_Formalism_MainNotions_InverseNormDecayBounds_decBd_add_left
import Theorems.hex_a9.hex_1a.Thm_Formalism_MainNotions_InverseNormDecayBounds_decBd_smul_right
import Theorems.hex_c4.hex_de.Thm_Formalism_MainNotions_InverseNormDecayBounds_decBd_smul_left
import Theorems.hex_56.hex_77.Thm_Formalism_MainNotions_InverseNormDecayBounds_decBd_gen
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InverseNormDecayBounds
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H] {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
namespace Formalism.MainNotions.InverseNormDecayBounds
theorem _root_.solution {σ : Formalism.FourierDecayAlt.B.Mat k r → (H →L[ℂ] H)} (hσ : IsDSHpk k r ε lam σ) {w0 : H} {a : ℝ}
    (ha : 0 ≤ a) (hD : DiagonalMatrixCoefficientPowerDecay σ w0 a) :
    ∀ u ∈ DDsp σ w0, ∀ u' ∈ DDsp σ w0, DecBd σ a u' u := by
  intro u hu u' hu'
  unfold DDsp at hu hu'
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨g, hg, rfl⟩ := hv
    induction hu' using Submodule.span_induction with
    | mem v' hv' =>
      obtain ⟨y, hy, rfl⟩ := hv'
      exact decBd_gen hσ ha hD hy hg
    | zero => exact decBd_zero_left σ a _
    | add a1 a2 _ _ h1 h2 => exact decBd_add_left h1 h2
    | smul c a1 _ h1 => exact decBd_smul_left c h1
  | zero => exact decBd_zero_right σ a u'
  | add a1 a2 _ _ h1 h2 => exact decBd_add_right h1 h2
  | smul c a1 _ h1 => exact decBd_smul_right c h1
end Formalism.MainNotions.InverseNormDecayBounds
