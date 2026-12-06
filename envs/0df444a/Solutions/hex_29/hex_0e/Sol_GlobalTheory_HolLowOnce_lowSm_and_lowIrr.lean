-- Prove2me | solution 1 for GlobalTheory.HolLowOnce.lowSm_and_lowIrr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:34:28.179763+00:00
-- url     : https://prove2.me/submissions/b00f9a01-00e3-4984-b7c1-7e40643ab0a6

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeLeSmoothVectors
import Definitions.hex_fa.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorMatrixCoeffHolomorphicType
import Definitions.hex_3d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOne
import Definitions.hex_2d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameBorelActsExtremalVectorByWeight
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDiscreteSeriesLowestKTypeSmoothIrredu
import Theorems.hex_45.hex_5e.Thm_GlobalTheory_DualPairCompare_exists_infFam
import Theorems.hex_7f.hex_02.Thm_GlobalTheory_HolDict_HolTo_dets_ne
import Theorems.hex_74.hex_e6.Thm_GlobalTheory_HolDict_ModelRep_model_rep
import Theorems.hex_49.hex_23.Thm_GlobalTheory_HolDict_VKill_borel_extVec
import Theorems.hex_bf.hex_b8.Thm_GlobalTheory_HolLowOnce_eq_zero_of_orth
import Theorems.hex_3b.hex_0f.Thm_GlobalTheory_HolLowOnce_exists_ext_mem
import Theorems.hex_4b.hex_ea.Thm_GlobalTheory_HolLowOnce_torEl_mem
import Theorems.hex_03.hex_f2.Thm_GlobalTheory_HolLowOnce_torus_wt
import Theorems.hex_12.hex_07.Thm_GlobalTheory_HolLowOnce_wt_int
import Theorems.hex_54.hex_c8.Thm_GlobalTheory_SmoothLowType_exists_lowK_le_sm
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolLowOnce
open GlobalTheory.HolDict.HolTo GlobalTheory.HolDict.CoefExt
theorem solution : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S), HolShape M →
    LowSm M ∧ GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicLowestType.LowIrr M := by
  intro D V S M hM
  choose S₀ hS₀ hsm using GlobalTheory.SmoothLowType.exists_lowK_le_sm D V S M
  have hU := fun τ => (M.ds τ).2.2.1
  choose v hvS hv1 hvw using fun τ => exists_ext_mem (hU τ) (hS₀ τ)
  have hv0 : ∀ τ, v τ ≠ 0 := fun τ h => by simpa [h] using hv1 τ
  choose w hw using fun τ c => wt_int (hU τ).1.1 (hv0 τ) (hvw τ) (arr (nNeg (M.ε τ)) c)
  have hW : WtIs M w := hw
  have hle : ∀ τ, S₀ τ ≤ lowKSub (M.ε τ) (M.lam τ) (M.σ τ) := fun τ =>
    le_sSup (s := {S | IsKTypeOf (M.ε τ) (M.σ τ) (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ)) S}) (hS₀ τ)
  have hE : IsExtVec M fun τ => ⟨v τ, hsm τ (hvS τ)⟩ := fun τ => ⟨hv1 τ, hle τ (hvS τ), hvw τ⟩
  obtain ⟨θ, hθ⟩ := GlobalTheory.DualPairCompare.exists_infFam D
  have key : ∀ τ, lowKSub (M.ε τ) (M.lam τ) (M.σ τ) = S₀ τ := fun τ => by
    refine le_antisymm (sSup_le fun T hT => ?_) (hle τ)
    have hT : IsKTypeOf (M.ε τ) (M.σ τ) (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ)) T := hT
    obtain ⟨v', hv'T, hv'1, hv'w⟩ := exists_ext_mem (hU τ) hT
    obtain ⟨hc, hR, hI, hx⟩ := GlobalTheory.HolDict.ModelRep.model_rep D V S M τ
    obtain ⟨ho, -⟩ := hx hM
    obtain ⟨hs, hk⟩ := GlobalTheory.HolDict.VKill.borel_extVec D θ V S M w _ hθ hM hW hE τ
    have hl : IsWtOn (Formalism.REAL.Kset (M.ε τ)) (M.σ τ) (extWt M τ) (v' - ⟪v τ, v'⟫_ℂ • v τ) := fun t ht => by
      rw [map_sub, map_smul, hv'w t ht, hvw τ t ht, smul_sub, smul_comm]
      rfl
    have hz : v' - ⟪v τ, v'⟫_ℂ • v τ = 0 :=
      eq_zero_of_orth ho hR hI hs (hv0 τ) hk _ (torEl_mem ho) (fun s => torus_wt M hW τ hl s (dets_ne ho).2) (by
        rw [← inner_conj_symm, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv1]
        simp)
    have hv'S : v' ∈ S₀ τ := by
      rw [sub_eq_zero.1 hz]
      exact Submodule.smul_mem _ _ (hvS τ)
    rcases hT.2.2.1 (T ⊓ S₀ τ) inf_le_left (fun g hg y hy => ⟨hT.2.1 g hg y hy.1, (hS₀ τ).2.1 g hg y hy.2⟩) with h | h
    · have : v' ∈ T ⊓ S₀ τ := ⟨hv'T, hv'S⟩
      rw [h, Submodule.mem_bot] at this
      simp [this] at hv'1
    · exact h ▸ inf_le_right
  exact ⟨fun τ => key τ ▸ hsm τ, fun τ => key τ ▸ hS₀ τ⟩
