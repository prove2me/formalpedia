-- Prove2me | Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
-- name    : HKOT23Verified_HKOT23FrameSpanProjection
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:47:01.992043+00:00
-- url     : https://prove2.me/theorems/de233271-d040-5f89-aca9-f7e6b23dfd6a
-- statement:
--   For a family $v_j\in\mathbb C^I$, define its coordinate matrix by $V_{ij}=(v_j)_i$. More generally, if $E$ is a finite-dimensional complex inner-product space and $v:J\to E$, define
--   $$P_v=\operatorname{proj}_{\operatorname{span}_{\mathbb C}\{v_j:j\in J\}}:E\to E.$$
--   The projection is the continuous orthogonal projection furnished by the subspace's star projection.
--
--   These definitions connect a frame described by vectors, its matrix columns, and the projection onto its actual span. No orthogonality or linear independence of the input family is required.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23FrameSpanProjection.lean, lines 32–53 (source module Solutions.HKOT23FrameSpanProjection). BHH16, https://arxiv.org/pdf/1208.0692v4, permutation-frame span and quasi-orthogonality arguments; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace HKOT23.BHH





noncomputable def euclideanFrameColumns {I J : Type*} (v : J → EuclideanSpace ℂ I) :
    Matrix I J ℂ := fun i j => (v j).ofLp i



noncomputable def frameSpanProjection {E J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (v : J → E) : E →L[ℂ] E := (Submodule.span ℂ (Set.range v)).starProjection







end HKOT23.BHH

end


