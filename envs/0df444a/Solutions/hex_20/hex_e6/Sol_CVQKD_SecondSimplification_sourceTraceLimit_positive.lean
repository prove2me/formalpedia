-- Prove2me | solution 1 for CVQKD.SecondSimplification.sourceTraceLimit_positive
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:18:33.051014+00:00
-- url     : https://prove2.me/submissions/49185a0f-7f4b-43b6-a0cc-3f07a4d859fb

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_85.hex_ed.Def_CVQKD_Channels_SourceApproximation
import Definitions.hex_f1.hex_86.Def_CVQKD_Channels_SourceConvergence
import Definitions.hex_95.hex_c1.Def_CVQKD_Channels_SourceSeries
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_68.hex_e4.Def_CVQKD_Purification_SeparableTensor
import Definitions.hex_3b.hex_fb.Def_CVQKD_SecondSimplification_SourceFinite
import Definitions.hex_cc.hex_87.Def_CVQKD_SecondSimplification_SourceLimit
import Definitions.hex_44.hex_29.Def_CVQKD_SecondSimplification_TraceNormCompleteness
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Theorems.hex_4a.hex_dc.Thm_CVQKD_SecondSimplification_finiteSourceState_pair_bound

noncomputable section

section
/-! The actual finite-ancillary outputs define a positive trace-one limit in
the genuine Hermitian trace norm. Only the source vector's squared-summable
coefficients enter this construction and its conditional identity. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement CVQKD.VirtualSymmetry CVQKD.Heterodyne ContinuousLinearMap
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [SeparableSpace G]

omit [SeparableSpace G] in
private theorem finiteSourceState_cauchy (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : CauchySeq (finiteSourceState n p N) := by
  have hc : CauchySeq (fun L => rankOneHermitian (evePhotonCutoff L (source n p))) :=
    ((continuous_rankOneHermitian.tendsto _).comp (evePhotonCutoff_tendsto (source n p))).cauchySeq
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨L,hL⟩ := Metric.cauchySeq_iff.mp hc ε hε
  refine ⟨L, fun i hi j hj => ?_⟩
  rw [dist_eq_norm]
  exact (finiteSourceState_pair_bound n p N i j).trans_lt
    (by simpa only [dist_eq_norm] using hL i hi j hj)

private theorem finiteSourceState_tendsto_traceLimit (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    Tendsto (finiteSourceState n p N) atTop (𝓝 (sourceTraceLimit n p N)) :=
  (finiteSourceState_cauchy n p N).tendsto_limUnder
end CVQKD.SecondSimplification
end

/-! The actual finite-ancillary outputs define a positive trace-one limit in
the genuine Hermitian trace norm. Only the source vector's squared-summable
coefficients enter this construction and its conditional identity. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement CVQKD.VirtualSymmetry CVQKD.Heterodyne ContinuousLinearMap
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [SeparableSpace G]

theorem solution (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : Positive (sourceTraceLimit n p N) := by
  apply (nonneg_iff_isPositive _).mp
  exact isClosed_Ici.mem_of_tendsto
    (operatorCLM.continuous.tendsto _ |>.comp (finiteSourceState_tendsto_traceLimit n p N))
    (Eventually.of_forall fun L => (nonneg_iff_isPositive _).mpr (finiteSourceOutput_positive n p N L))
