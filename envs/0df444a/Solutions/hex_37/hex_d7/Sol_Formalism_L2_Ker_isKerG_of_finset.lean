-- Prove2me | solution 1 for Formalism.L2.Ker.isKerG_of_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:05:45.074782+00:00
-- url     : https://prove2.me/submissions/c5fd1fcf-116a-44a8-b8be-a9b78ae37b0f

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Finset ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution {κ : Type} (H : Sesq V) (Λ : AddSubgroup V) (e : V → ℂ) (s : Finset κ) (r : κ → ℂ) (t : κ → V)
    (hr : ∀ k ∈ s, IntOff S (r k)) (ht : ∀ k ∈ s, TorS Λ S (t k)) :
    IsKerG H Λ S e fun z => ∑ k ∈ s, r k * opU H (t k) e z := by
  refine ⟨s.card, fun k => r (s.equivFin.symm k), fun k => t (s.equivFin.symm k), fun k => hr _ (Finset.coe_mem _),
    fun k => ht _ (Finset.coe_mem _), ?_⟩
  funext z
  rw [← Finset.sum_coe_sort s]
  exact (Equiv.sum_comp s.equivFin.symm fun k : s => r k * opU H (t k) e z).symm
end Formalism.L2.Ker
