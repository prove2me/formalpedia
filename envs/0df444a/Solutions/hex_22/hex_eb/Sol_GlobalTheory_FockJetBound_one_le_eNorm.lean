-- Prove2me | solution 1 for GlobalTheory.FockJetBound.one_le_eNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:31:46.358012+00:00
-- url     : https://prove2.me/submissions/7d8ae25d-47a9-4b84-8d14-5b5c30e3d0ce

import Mathlib
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbLLMem
import Definitions.hex_8d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntAt
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_de.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockNormExtremalVectorEqBoundedNat
import Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
import Definitions.hex_bf.hex_d2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SumIcoTsubTelescope
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstJetOperatorNormCauchyBound
import Theorems.hex_c3.hex_45.Thm_GlobalTheory_FockJetBound_fockS_self
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_67.hex_78.Thm_GlobalTheory_ExtremalNorm_fockS_extremal_eq_nat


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
namespace GlobalTheory.FockJetBound
theorem _root_.solution {n : ℕ} (l : DomWeight n) : 1 ≤ eNorm l := by
  obtain ⟨s, hs, -, h⟩ := GlobalTheory.ExtremalNorm.fockS_extremal_eq_nat n l (∑ i, l.natW i)
    (fun i => Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
  have h2 := h ℂ
  rw [fockS_self] at h2
  have h3 : fockNormSq (extremal ℂ n l) = (s : ℝ) := by exact_mod_cast h2
  unfold eNorm
  rw [h3]
  exact_mod_cast hs
end GlobalTheory.FockJetBound
