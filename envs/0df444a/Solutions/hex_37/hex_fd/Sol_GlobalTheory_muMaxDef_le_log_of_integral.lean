-- Prove2me | solution 1 for GlobalTheory.muMaxDef_le_log_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:47:40.401183+00:00
-- url     : https://prove2.me/submissions/386831a3-3ca7-49b5-b50d-3fc0c209ff9d

import Mathlib
import Definitions.hex_40.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NegRankMulLogLeLogCovolumeHermitianStatement
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_cd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MaxSlopeLeLogOfIntegralHermitianForm
import Theorems.hex_d6.hex_f1.Thm_Formalism_ExtensionFiltration_rkK_pos
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_d4.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_fg_of_le
import Theorems.hex_54.hex_01.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_muDef_eq_log
import Theorems.hex_e9.hex_a4.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_muMaxDef_le
import Theorems.hex_22.hex_19.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_rkK_pos
import Theorems.hex_c6.hex_f2.Thm_GlobalTheory_T_neg_rank_mul_log_le_log_covolume_hermitian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (v₀ : InfinitePlace K), IsConjAt v₀ → ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) K) (X : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ), IsRatHerm (cmMax K) H X → ∀ (s : ℕ), 0 < s → ∀ L : Submodule (𝓞 K) (Fin d → K), L.FG → L ≠ ⊥ → (∀ x ∈ L, ∀ y ∈ L, (s : K) * (star x ⬝ᵥ H *ᵥ y) ∈ (algebraMap (𝓞 K) K).range) → Formalism.HN.muMaxDef (Pi.basisFun K (Fin d)) X L ≤ Real.log s := by
  intro K _ _ _ _ v₀ hv d H X hH s hs L hL hL0 hint
  have hX : ∀ v, IsUnit (X v).det := fun v => (hH.2 v).1
  refine Formalism.LFunctionChainParameters.slopeLatticeData.muMaxDef_le _ X hL0 fun Q hQ hQ0 => ?_
  have hQfg : Q.FG := Formalism.LFunctionChainParameters.slopeLatticeData.fg_of_le hL hQ
  have h := GlobalTheory.T.neg_rank_mul_log_le_log_covolume_hermitian K v₀ hv d H X hH s hs Q hQfg fun x hx y hy => hint x (hQ hx) y (hQ hy)
  rw [Formalism.LFunctionChainParameters.slopeLatticeData.muDef_eq_log _ X hX hQfg hQ0]
  have hj : (0 : ℝ) < (Formalism.HN.rkK Q : ℝ) := by exact_mod_cast Formalism.LFunctionChainParameters.slopeLatticeData.rkK_pos hQ0
  have hn : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  unfold Formalism.DivisionValues.lcv at h
  have e : -(2 * Real.log (Formalism.HN.ht (Pi.basisFun K (Fin d)) X Q)) /
      ((Module.finrank ℚ K : ℝ) * (Formalism.HN.rkK Q : ℝ)) =
      -((2 / (Module.finrank ℚ K : ℝ)) * Real.log (Formalism.HN.ht (Pi.basisFun K (Fin d)) X Q)) /
        (Formalism.HN.rkK Q : ℝ) := by
    field_simp
  rw [e, div_le_iff₀ hj]
  linarith
end GlobalTheory
