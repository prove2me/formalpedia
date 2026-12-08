-- Prove2me | solution 1 for GlobalTheory.MidUnfold.proj_mul_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:01:37.314807+00:00
-- url     : https://prove2.me/submissions/53fb203e-0b92-4e49-9dbb-76ef7dd3e40a

import Mathlib
import Definitions.hex_73.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarFundamentalDomainOneFlagTwo
import Definitions.hex_05.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTripleCompatibility
import Definitions.hex_b5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactFundamentalSet
import Definitions.hex_57.hex_d8.Def_Development_AutomorphicArithmetic_LocalEmbeddings_SemiUnfold
import Definitions.hex_85.hex_06.Def_Development_AutomorphicArithmetic_LocalEmbeddings_MidUnfold
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_8a.hex_ae.Thm_GlobalTheory_SwapShearLines_inv_mulVec_of
import Theorems.hex_d5.hex_90.Thm_GlobalTheory_SwapShearLines_pair_incV
import Theorems.hex_8a.hex_81.Thm_GlobalTheory_ThK_DescB_FlagTwoDom_proj_unip
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_72.hex_07.Thm_P2M_GlobalTheory_LeviPlaneSection_cA_inclR__eaa8f29c5d21
import Theorems.hex_e6.hex_ba.Thm_P2M_GlobalTheory_SwapShearLines_cA_inclR__dc5b1ee4975f
import Theorems.hex_48.hex_63.Thm_P2M_GlobalTheory_SwapShearLines_incM_mulVec__da9821fb18d2
import Theorems.hex_2a.hex_e6.Thm_P2M_GlobalTheory_SwapShearLines_incM_mul__baa9dce910cc
import Theorems.hex_88.hex_b0.Thm_P2M_GlobalTheory_SwapShearLines_incV_add__dbe5ebb222ce
import Theorems.hex_0e.hex_c4.Thm_P2M_GlobalTheory_SwapShearLines_incV_smul__65d391018bb7
import Theorems.hex_97.hex_8e.Thm_P2M_GlobalTheory_SwapShearLines_incV_sub__6bd2bd1fd15f
import Theorems.hex_f1.hex_a9.Thm_P2M_GlobalTheory_SwapShearLines_incV_zero__5c3cc7161013
import Theorems.hex_02.hex_c5.Thm_P2M_GlobalTheory_ThK_FlagSemi_IsProj_levi___0a8def1a399d
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.MidUnfold
open Matrix GlobalTheory.ThK.FlagSemi
open GlobalTheory.SwapShearLines (incM_mulVec' incM_mul' inv_mulVec_of pair_incV incV_add' incV_smul' incV_sub' incV_zero' cA_inclR')
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d d₁ e : ℕ}
variable {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {H₂ : Plane E d₁ e}
  {π : Matrix (Fin d₁) (Fin d) E} (hF : IsFrame σ W.J W₁.J H' π) (hS : Spans F H₂) {w : UA σ W.J} (hw : IsSwap H' H₂ w)
namespace GlobalTheory.MidUnfold
theorem _root_.solution {n : UA σ W.J} (hn : n ∈ unip σ W H') (g : UA σ W₁.J) (z : Fin d₁ → AE F E) :
    incM F π *ᵥ (mat (n * hF.1.levi g) *ᵥ (incM F H'.ι *ᵥ z)) = mat g *ᵥ z := by
  have := GlobalTheory.ThK.DescB.FlagTwoDom.proj_unip hF hn (mat g *ᵥ z) 0
  rw [zero_smul, add_zero] at this
  rw [mat_mul, ← mulVec_mulVec, hF.1.levi_ι, this]
end GlobalTheory.MidUnfold
