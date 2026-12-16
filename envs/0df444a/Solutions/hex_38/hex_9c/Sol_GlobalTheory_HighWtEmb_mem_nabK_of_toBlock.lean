-- Prove2me | solution 1 for GlobalTheory.HighWtEmb.mem_nabK_of_toBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:16:48.209113+00:00
-- url     : https://prove2.me/submissions/d5b3c737-d5ed-4bf9-8e50-47fb825f73bd

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_b1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualWeylProductSpanOfFactorwiseDualWeyl
import Theorems.hex_79.hex_19.Thm_GlobalTheory_HighWtEmb_NabInter_coeff_coeff_commAlgEquiv
import Theorems.hex_5f.hex_2c.Thm_GlobalTheory_HighWtEmb_NabInter_dualWeyl_mr
import Theorems.hex_f5.hex_a3.Thm_P2M_GlobalTheory_HighWtEmb_NabInter___eq_toBlock_5a15a54ca8e8
import Theorems.hex_1f.hex_28.Thm_GlobalTheory_HighWtEmb_NabInter_mem_span_gen_univ
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWtEmb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HighWtEmb
open NabInter
namespace GlobalTheory.HighWtEmb
theorem _root_.solution : ∀ (k : Type) [Field k] (N : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (ν : ι → Fin N → ℕ) (P : MvPolynomial (BVar N ι) k),
    (∀ τ, toBlock k N τ P ∈ dualWeyl (MvPolynomial (OVar N τ) k) N N (ν τ)) → P ∈ nabK k N ν := by
  intro k _ N ι _ _ ν P hP
  have h : ∀ τ β, coeff β (Ψ N τ P) ∈ dualWeyl k N N (ν τ) := by
    intro τ β
    have := dualWeyl_mr (lcoeff k β) N N (ν τ) _ (hP τ)
    convert this using 1
    ext m
    rw [Ψ_eq_toBlock, coeff_mr, lcoeff_apply, coeff_coeff_commAlgEquiv]
  have := mem_span_gen_univ N (fun τ => dualWeyl k N N (ν τ)) P h
  refine Submodule.span_mono ?_ this
  rintro Q ⟨f, hf, rfl⟩
  exact ⟨f, fun τ => hf τ (Finset.mem_univ τ), rfl⟩
end GlobalTheory.HighWtEmb
