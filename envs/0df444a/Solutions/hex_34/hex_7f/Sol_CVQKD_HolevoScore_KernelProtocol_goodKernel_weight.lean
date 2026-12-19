-- Prove2me | solution 1 for CVQKD.HolevoScore.KernelProtocol.goodKernel_weight
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:22.848772+00:00
-- url     : https://prove2.me/submissions/bc5f3ebe-1327-47f1-aa4c-9a77957e544c

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

section
/-! A single actual trace-nonincreasing classical transition from full XYE
records to private Z and the entire pre-hashing public transcript. The raw
uniform target is private randomness; only F_ver is an independent public seed.
The same kernel is applied to the real density and its full witness. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory TopologicalSpace CVQKD.VirtualSymmetry
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/

set_option linter.unusedSectionVars false in
/-- A full output fixes both sampled seeds; it never announces the raw target
as part of the public transcript. -/
private theorem output_seed_eq {z : RawTargets n} {c : Announcement n q} {f : F}
    {s : Syndrome m} {t : VerificationTag r} {u v : Unit}
    (a : RawTargets n × F) (p : Outcome n × Outcome n)
    (h : P.output a.1 a.2 p = (z,c,f,s,t,u,v)) : a = (z,f) := by
  apply Prod.ext
  · exact congrArg (fun b : RawTargets n × P.PublicTranscript => b.1) h
  · exact congrArg (fun b : RawTargets n × P.PublicTranscript => b.2.2.1) h
end KernelProtocol
end CVQKD.HolevoScore
end

/-! A single actual trace-nonincreasing classical transition from full XYE
records to private Z and the entire pre-hashing public transcript. The raw
uniform target is private randomness; only F_ver is an independent public seed.
The same kernel is applied to the real density and its full witness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory TopologicalSpace CVQKD.VirtualSymmetry
open CVQKD
open CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD.HolevoScore.KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)

theorem solution (z : RawTargets n) (c : Announcement n q) (f : F)
    (s : Syndrome m) (t : VerificationTag r) (u v : Unit)
    (p : Outcome n × Outcome n) :
    P.goodKernel.weight (z,c,f,s,t,u,v) p =
      ((2 : ℝ) ^ (2*n))⁻¹ * P.seedProbability f *
        if P.goodAccepted z p ∧ announce n P.divisible q z p.2 = c ∧
          P.syndrome z = s ∧ P.verification f z = t then 1 else 0 := by
  classical
  cases u
  cases v
  simp only [goodKernel, randomizedSelectionKernel, Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single (z,f)]
  · simp only [output, Prod.mk.injEq, true_and, and_true, jointSeedProbability]
    split_ifs <;> simp_all
  · intro a _ hne
    apply if_neg
    intro h
    exact hne (P.output_seed_eq a p h.2)
  · simp
