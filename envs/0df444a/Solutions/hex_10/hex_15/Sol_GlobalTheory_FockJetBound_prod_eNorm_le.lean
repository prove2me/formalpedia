-- Prove2me | solution 1 for GlobalTheory.FockJetBound.prod_eNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:49:29.362489+00:00
-- url     : https://prove2.me/submissions/c6614577-2ecb-4a2c-87dc-c356a84cc8dd

import Mathlib
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbLLMem
import Definitions.hex_8d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntAt
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_de.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockNormExtremalVectorEqBoundedNat
import Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
import Definitions.hex_bf.hex_d2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SumIcoTsubTelescope
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstJetOperatorNormCauchyBound
import Theorems.hex_22.hex_eb.Thm_GlobalTheory_FockJetBound_one_le_eNorm
import Theorems.hex_68.hex_07.Thm_GlobalTheory_FockJetBound_eNorm_le
import Theorems.hex_8e.hex_93.Thm_GlobalTheory_FockJetBound_fact_le
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.MvPoly
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (sharp)
open GlobalTheory.JetPoint (expL expR)
noncomputable section
open GlobalTheory GlobalTheory.FockJetBound
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.FockJetBound
theorem _root_.solution (lam : ι → DomWeight a) {T : ℝ} (ha : (a : ℝ) ≤ T)
    (hd : ((∑ τ, ∑ i, (lam τ).natW i : ℕ) : ℝ) ≤ T) :
    ∏ τ, eNorm (lam τ) ≤ T ^ (3 * ∑ τ, ∑ i, (lam τ).natW i) := by
  have hT : (0 : ℝ) ≤ T := le_trans (Nat.cast_nonneg _) ha
  rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  · intro τ _
    exact le_trans zero_le_one (one_le_eNorm _)
  · intro τ _
    have hdτ : ((∑ i, (lam τ).natW i : ℕ) : ℝ) ≤ T := by
      refine le_trans (Nat.cast_le.mpr ?_) hd
      exact Finset.single_le_sum (f := fun τ => ∑ i, (lam τ).natW i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ τ)
    have h2 : ((∑ i, (lam τ).natW i).factorial : ℝ) ≤ T ^ (∑ i, (lam τ).natW i) := fact_le hdτ
    have h3 : ((a : ℝ) ^ (∑ i, (lam τ).natW i)) ^ 2 ≤ (T ^ (∑ i, (lam τ).natW i)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) ha _) 2
    calc eNorm (lam τ)
        ≤ ((∑ i, (lam τ).natW i).factorial : ℝ) * ((a : ℝ) ^ (∑ i, (lam τ).natW i)) ^ 2 := eNorm_le (lam τ)
      _ ≤ T ^ (∑ i, (lam τ).natW i) * (T ^ (∑ i, (lam τ).natW i)) ^ 2 :=
          mul_le_mul h2 h3 (by positivity) (pow_nonneg hT _)
      _ = T ^ (3 * ∑ i, (lam τ).natW i) := by ring
end GlobalTheory.FockJetBound
