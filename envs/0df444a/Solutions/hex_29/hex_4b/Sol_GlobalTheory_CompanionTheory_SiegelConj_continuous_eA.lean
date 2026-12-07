-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelConj.continuous_eA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:28:28.4867+00:00
-- url     : https://prove2.me/submissions/34bd9e63-c6a3-4463-ad49-ce403938ceef

import Mathlib
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleMulSingle
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_5e.hex_be.Thm_GlobalTheory_Orb_archMat_apply
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add
import Theorems.hex_4a.hex_2a.Thm_PositivityTheory_ThKEst_Sieg_realAd_inf
import Theorems.hex_07.hex_16.Thm_PositivityTheory_ThKEst_Sieg_realAd_snd
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelConj
open GlobalTheory.Orb (archMat archMat_apply archMat_eq_archEquiv)
open PositivityTheory.ThKEst (rId)
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero' realAd_inf realAd_snd)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (realAd)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.CompanionTheory.SiegelConj
theorem _root_.solution [IsTotallyReal F] : Continuous (eA F E) := by
  have := GlobalTheory.Doubling.isTopologicalRing_tens (F := F) (E := E) (R := AF F)
  have : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  have : ContinuousSMul (AF F) (AF F ⊗[F] E) := IsModuleTopology.toContinuousSMul (AF F) _
  have h1 : Continuous fun x : ℝ => (1 + realAd F (x - 1) : AF F) := by
    refine Continuous.prodMk (f := fun t => (1 + realAd F (t - 1) : AF F).1) (g := fun t => (1 + realAd F (t - 1) : AF F).2)
      (continuous_pi fun w => ?_) ?_
    · refine (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.continuous_iff.2 ?_
      have : (InfinitePlace.Completion.extensionEmbedding w) ∘ (fun t => (1 + realAd F (t - 1) : AF F).1 w) =
          fun t : ℝ => (t : ℂ) := funext fun t => by
        change InfinitePlace.Completion.extensionEmbedding w (1 + (realAd F (t - 1)).1 w) = _
        rw [map_add, map_one, realAd_inf]
        push_cast
        ring
      rw [this]
      fun_prop
    · have : (fun t => (1 + realAd F (t - 1) : AF F).2) = fun _ => (1 : Af F) := funext fun t => add_zero _
      rw [this]
      exact continuous_const
  exact (continuous_algebraMap (AF F) (AF F ⊗[F] E)).comp h1
end GlobalTheory.CompanionTheory.SiegelConj
