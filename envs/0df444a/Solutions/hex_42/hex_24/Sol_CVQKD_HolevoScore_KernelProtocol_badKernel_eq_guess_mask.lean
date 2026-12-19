-- Prove2me | solution 1 for CVQKD.HolevoScore.KernelProtocol.badKernel_eq_guess_mask
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:27:17.347421+00:00
-- url     : https://prove2.me/submissions/797c8d27-d904-4c19-af6b-e146b71071c0

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_42.hex_bf.Def_CVQKD_HolevoScore_Kernel_Correctness
import Definitions.hex_d3.hex_06.Def_CVQKD_HolevoScore_Kernel_Joint
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! The actual decoded raw string is retained before hashing. Every marginal
and mismatch identity is derived from the existing accepted/bad kernels. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.HolevoScore
open CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)

theorem solution (i : RawTargets n × P.PublicTranscript) (xy : Records n) :
    P.badKernel.weight i xy =
      if P.guess i.1 xy = some i.1 then 0 else P.acceptedKernel.weight i xy := by
  simp only [badKernel, acceptedKernel, randomizedSelectionKernel, Set.mem_ofPred_eq]
  by_cases hg : P.guess i.1 xy = some i.1
  · simp only [hg, ite_true]
    apply Finset.sum_eq_zero
    intro a _
    apply if_neg
    rintro ⟨⟨_,hbad⟩,ho⟩
    have hz : a.1 = i.1 := congrArg Prod.fst ho
    exact hbad (by simpa only [hz] using hg)
  · simp only [hg, ite_false]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ho : P.output a.1 a.2 xy = i
    · have hz : a.1 = i.1 := congrArg Prod.fst ho
      have hga : P.guess a.1 xy ≠ some a.1 := by simpa only [hz] using hg
      simp [ho, hga]
    · simp [ho]
