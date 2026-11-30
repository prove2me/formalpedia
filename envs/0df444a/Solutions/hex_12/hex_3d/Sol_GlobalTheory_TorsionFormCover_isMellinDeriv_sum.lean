-- Prove2me | solution 1 for GlobalTheory.TorsionFormCover.isMellinDeriv_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:57:41.723736+00:00
-- url     : https://prove2.me/submissions/0cbb12ab-71b6-4c9a-a4ca-e7befa946560

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_e7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLeStatement
import Definitions.hex_ac.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralRatioStatement
import Definitions.hex_60.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralFinsetSumStatement
import Definitions.hex_b6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralZeroOfTwistedPeriodicStatement
import Definitions.hex_ab.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionTwistDecompositionStatement
import Definitions.hex_f3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinearStatement
import Definitions.hex_83.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtSuperconnFibreStatement
import Definitions.hex_09.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFinsetSumOfPeriodic
import Theorems.hex_4a.hex_41.Thm_GlobalTheory_TorsionFormCover_isMellinDeriv_zero
import Theorems.hex_8d.hex_71.Thm_GlobalTheory_TorsionFormCover_isMellinDeriv_add
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.mem_prodLpLattice



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionFormCover
namespace GlobalTheory.TorsionFormCover
theorem _root_.solution {ι : Type} (s : Finset ι) (F : ι → ℝ → ℂ) (T : ι → ℂ)
    (hF : ∀ i ∈ s, IsMellinDeriv (F i) (T i)) :
    IsMellinDeriv (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMellinDeriv_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact isMellinDeriv_add (hF i (Finset.mem_insert_self _ _))
      (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))
end GlobalTheory.TorsionFormCover
