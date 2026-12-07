-- Prove2me | solution 1 for PositivityTheory.ThKF0.exists_ne_of_surjOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:28:15.51657+00:00
-- url     : https://prove2.me/submissions/7c35b4b4-b12c-4ac8-81d5-12eea53c504c

import Definitions.hex_b2.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EqZeroOfTheta
import Definitions.hex_20.hex_21.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MCSpan
import Definitions.hex_92.hex_de.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_RealSt
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_28.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOriginStatement
import Definitions.hex_0a.hex_95.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsNeOfSurjOn
import Theorems.hex_bb.hex_13.Thm_GlobalTheory_T_exists_adelicSchwartz_ne_zero_at_origin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKF0
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF0
theorem _root_.solution {e : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → AF F) → ℂ)} (h : Set.SurjOn e (schA F κ : Set _) (schA F κ : Set _)) :
    ∃ Φ ∈ schA F κ, e Φ ≠ 0 := by
  obtain ⟨φ, hφ, h0⟩ := GlobalTheory.T.exists_adelicSchwartz_ne_zero_at_origin F κ
  obtain ⟨Φ, hΦ, rfl⟩ := h hφ
  exact ⟨Φ, hΦ, fun h1 => h0 (by rw [h1]; rfl)⟩
end PositivityTheory.ThKF0
