-- Prove2me | Definitions.hex_74.hex_ff.Def_HKOT23Verified_HKOT23TensorGroundFrameBound
-- name    : HKOT23Verified_HKOT23TensorGroundFrameBound
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:55:01.360257+00:00
-- url     : https://prove2.me/theorems/74ff1561-fac9-5ed2-b696-55fa69c771b5
-- statement:
--   For $n,m,k\in\mathbb N$ with $n+m\ge2$, let $G_{n+m,k}$ be the spectral ground projection of the actual adjacent moment Hamiltonian on $n+m$ qubits. Put $I=(\operatorname{Fin}(k+1)\to\operatorname{Fin}(2))^2$. Define the continuous operator on $\mathbb C^{I^n}\otimes\mathbb C^{I^m}$ obtained by first reindexing $G_{n+m,k}$ into consecutive site coordinates and then conjugating by the ordered word-joining isometry.
--
--   This is the actual Hamiltonian ground projection expressed on two physical blocks, with no cardinality-based reordering of the sites. The bundle also supplies the local Hilbert and completeness instances on this tensor product; the comparison with a permutation frame is a separate estimate.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23TensorGroundFrameBound.lean, lines 11–50 (source module Solutions.HKOT23TensorGroundFrameBound). BHH16, https://arxiv.org/pdf/1208.0692v4, ground-space projection (58) and tensor-frame estimates; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_e1.hex_6d.Def_HKOT23Verified_HKOT23GroundChainCoordinates
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_b0.hex_c7.Def_HKOT23Verified_HKOT23WordTensorCoordinates
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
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
open scoped TensorProduct Matrix.Norms.L2Operator

namespace HKOT23.BHH
open InnerProductSpace

noncomputable local instance groundWordTensorNorm (I : Type*) [Fintype I] (n m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℂ (Fin n → I) ⊗[ℂ] EuclideanSpace ℂ (Fin m → I)) :=
  TensorProduct.instNormedAddCommGroup

noncomputable local instance groundWordTensorInner (I : Type*) [Fintype I] (n m : ℕ) :
    InnerProductSpace ℂ (EuclideanSpace ℂ (Fin n → I) ⊗[ℂ] EuclideanSpace ℂ (Fin m → I)) :=
  TensorProduct.instInnerProductSpace

noncomputable local instance groundWordTensorComplete (I : Type*) [Fintype I] (n m : ℕ) :
    CompleteSpace (EuclideanSpace ℂ (Fin n → I) ⊗[ℂ] EuclideanSpace ℂ (Fin m → I)) :=
  FiniteDimensional.complete ℂ _





/-- The actual ground projector on a joined block, expressed on its
two tensor factors. It is the Hamiltonian spectral projector transported
by the explicitly ordered coordinate equivalences. -/
noncomputable def tensorBlockGround (n m : ℕ) (h : 2 ≤ n+m) (k : ℕ) :=
  (wordTensorJoin (I := ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2))) n m).conjStarAlgEquiv.symm
    ((Matrix.toEuclideanCLM (𝕜 := ℂ))
      (section5_reindex_hom (momentChainEquiv 2 k (n+m)) (localGroundProjection h k)))





end HKOT23.BHH

end


