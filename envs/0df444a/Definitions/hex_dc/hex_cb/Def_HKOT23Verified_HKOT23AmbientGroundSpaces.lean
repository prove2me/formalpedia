-- Prove2me | Definitions.hex_dc.hex_cb.Def_HKOT23Verified_HKOT23AmbientGroundSpaces
-- name    : HKOT23Verified_HKOT23AmbientGroundSpaces
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T21:57:57.431928+00:00
-- url     : https://prove2.me/theorems/dccbe088-d253-5263-b74e-14856425ba61
-- statement:
--   Let $E$ be a finite-dimensional complex inner-product space, let $J$ be a decidable edge index type, let $P_j:E\to E$ be continuous complex-linear operators, and let $s\subseteq J$ be finite. Define
--   $$\mathcal G_s=\bigcap_{j\in s}\ker(P_j-I)=\{x\in E:P_jx=x\text{ for every }j\in s\},\qquad G_s=\operatorname{proj}_{\mathcal G_s}.$$
--   Every edge set uses the same fixed ambient space $E$, and $G_s$ is its actual orthogonal projection onto the specified common fixed space. The definitions allow arbitrary supplied operators $P_j$; when the $P_j$ are the local Haar projectors, $\mathcal G_s$ is their common ground space.
--
--   These objects provide the common-space ground projections used in the chain martingale argument. They impose no quantitative mixing estimate or positive spectral-gap bound.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23AmbientGroundSpaces.lean, lines 10–30 (source module Solutions.HKOT23AmbientGroundSpaces). Supporting ambient-space definitions for the BHH16 ground-space and martingale analysis, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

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

namespace HKOT23.BHH

variable {J E : Type*} [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The common fixed space of the local projectors on a set of edges.
All edge sets use one fixed ambient chain Hilbert space. -/
def edgeGroundSpace (P : J → E →L[ℂ] E) (s : Finset J) : Submodule ℂ E :=
  ⨅ j ∈ s, LinearMap.ker (P j-1).toLinearMap





/-- The actual common-ground orthogonal projection, rather than a
sequence of unrelated projectors assumed to satisfy nesting. -/
noncomputable def edgeGroundProjection (P : J → E →L[ℂ] E) (s : Finset J) :
    E →L[ℂ] E := (edgeGroundSpace P s).starProjection















end HKOT23.BHH

end


