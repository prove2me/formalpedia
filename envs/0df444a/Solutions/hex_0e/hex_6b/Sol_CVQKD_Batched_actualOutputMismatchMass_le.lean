-- Prove2me | solution 1 for CVQKD.Batched.actualOutputMismatchMass_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:30:19.502977+00:00
-- url     : https://prove2.me/submissions/6a423ac0-ad3f-4278-923b-b3de8b93d289

import Definitions.hex_16.hex_79.Def_CVQKD_Batched_Output
import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_d3.hex_06.Def_CVQKD_HolevoScore_Kernel_Joint
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_c6.hex_d2.Thm_CVQKD_Batched_decodedKernel_mapDensity_relabel
import Theorems.hex_5a.hex_0b.Thm_CVQKD_HolevoScore_KernelProtocol_actualOutputMismatchMass_le

noncomputable section

section
/-! Both actual final keys, the v0.25 transcripts, and arbitrary Eve.
Accepted operator states transport exactly; the newly constructed abort blocks
cancel only against the new ideal output. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Security CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

omit [SeparableSpace E] [Fintype K] [Fintype F] in
private theorem actualKeyBlocks_relabel (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) (j : AcceptedKeyLabel P F K) :
    actualKeyBlocks P p hash w j = P.actualKeyBlocks p hash w (keyEquiv P F K j) := by
  simp only [actualKeyBlocks, decodedKernel_mapDensity_relabel]
  rfl

omit [SeparableSpace E] in
private theorem actualOutputMismatchMass_relabel (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    actualOutputMismatchMass P p hash w = P.actualOutputMismatchMass p hash w := by
  unfold actualOutputMismatchMass KernelProtocol.actualOutputMismatchMass
  simp_rw [actualKeyBlocks_relabel]
  exact (keyEquiv P F K).sum_comp (fun i => if i.1.2.1 = i.1.2.2 then 0 else realTrace (P.actualKeyBlocks p hash w i))
end CVQKD.Batched
end

/-! Both actual final keys, the v0.25 transcripts, and arbitrary Eve.
Accepted operator states transport exactly; the newly constructed abort blocks
cancel only against the new ideal output. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Batched
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Security CVQKD.Parallel.Extraction
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

theorem solution (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) :
    actualOutputMismatchMass P p hash w ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [actualOutputMismatchMass_relabel]
  exact P.actualOutputMismatchMass_le p hp hash hi hwp hm
