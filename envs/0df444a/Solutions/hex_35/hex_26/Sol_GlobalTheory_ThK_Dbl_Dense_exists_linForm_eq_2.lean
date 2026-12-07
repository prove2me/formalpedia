-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Dense.exists_linForm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:26:10.297714+00:00
-- url     : https://prove2.me/submissions/5aee405f-8733-4d63-9e39-ecdab6a96afe

import Mathlib
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_99.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExtensionEmbeddingEvInfRealAd
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
import Definitions.hex_9e.hex_87.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExistsAdelePiInf
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Theorems.hex_a6.hex_63.Thm_GlobalTheory_ThK_Dbl_Dense_linForm_apply
import Theorems.hex_a4.hex_30.Thm_GlobalTheory_ThK_Dbl_Dense_exists_trace_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open mixedEmbedding
namespace GlobalTheory.ThK.Dbl.Dense
theorem _root_.solution {κ : Type} [Fintype κ] (l : (κ → mixedSpace F) →ₗ[ℝ] ℝ) :
    ∃ B : κ → mixedSpace F, ∀ y, l y = linForm B y := by
  classical
  choose B hB using fun i => exists_trace_eq (F := F) (l ∘ₗ LinearMap.single ℝ (fun _ => mixedSpace F) i)
  refine ⟨B, fun y => ?_⟩
  rw [linForm_apply, map_sum]
  conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
  exact Finset.sum_congr rfl fun i _ => hB i (y i)
end GlobalTheory.ThK.Dbl.Dense
