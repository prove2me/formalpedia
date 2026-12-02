-- Prove2me | Definitions.hex_c6.hex_ed.Def_HKOT23Verified_HKOT23SplitGroundProjections
-- name    : HKOT23Verified_HKOT23SplitGroundProjections
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:49.99236+00:00
-- url     : https://prove2.me/theorems/c6edb392-42f7-5a9a-aa00-c99332d20a31
-- statement:
--   Given a finite family $v_j$ in a local Euclidean space, define three orthogonal projections on blocks of lengths $n,\ell,1$: the identity tensored with the span projection of $v_j^{\otimes\ell}\otimes v_j$, the prefix span projection tensored with identity, and the span projection of $v_j^{\otimes n}\otimes(v_j^{\otimes\ell}\otimes v_j)$. Explicit associators place all three operators on the same Hilbert space.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23SplitGroundProjections.lean. https://arxiv.org/pdf/1208.0692v4

import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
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
open scoped TensorProduct

namespace HKOT23.BHH

noncomputable local instance splitGroundNorm (I : Type*) [Fintype I] (n ell : ℕ) :
    NormedAddCommGroup (SplitChainSpace I n ell) := TensorProduct.instNormedAddCommGroup

noncomputable local instance splitGroundInner (I : Type*) [Fintype I] (n ell : ℕ) :
    InnerProductSpace ℂ (SplitChainSpace I n ell) := TensorProduct.instInnerProductSpace

noncomputable local instance splitGroundComplete (I : Type*) [Fintype I] (n ell : ℕ) :
    CompleteSpace (SplitChainSpace I n ell) := FiniteDimensional.complete ℂ _



noncomputable local instance splitGroundLeftNorm (I : Type*) [Fintype I] (n ell : ℕ) :
    NormedAddCommGroup ((EuclideanSpace ℂ (Fin n → I) ⊗[ℂ] EuclideanSpace ℂ (Fin ell → I)) ⊗[ℂ]
      EuclideanSpace ℂ I) := TensorProduct.instNormedAddCommGroup

noncomputable local instance splitGroundLeftInner (I : Type*) [Fintype I] (n ell : ℕ) :
    InnerProductSpace ℂ ((EuclideanSpace ℂ (Fin n → I) ⊗[ℂ] EuclideanSpace ℂ (Fin ell → I)) ⊗[ℂ]
      EuclideanSpace ℂ I) := TensorProduct.instInnerProductSpace

noncomputable local instance splitGroundLeftComplete (I : Type*) [Fintype I] (n ell : ℕ) :
    CompleteSpace ((EuclideanSpace ℂ (Fin n → I) ⊗[ℂ] EuclideanSpace ℂ (Fin ell → I)) ⊗[ℂ]
      EuclideanSpace ℂ I) :=
  (TensorProduct.assocIsometry ℂ (EuclideanSpace ℂ (Fin n → I))
    (EuclideanSpace ℂ (Fin ell → I)) (EuclideanSpace ℂ I)).toIsometryEquiv.completeSpace_iff.mpr
      (splitGroundComplete I n ell)



noncomputable def splitLocalProjection {I J : Type*} [Fintype I]
    (v : J → EuclideanSpace ℂ I) (n ell : ℕ) : SplitChainSpace I n ell →L[ℂ] SplitChainSpace I n ell :=
  TensorProduct.mapL (1:EuclideanSpace ℂ (Fin n → I) →L[ℂ] _)
    (frameSpanProjection (fun j => tensorVector (v j) ell ⊗ₜ[ℂ] v j))

noncomputable def splitPrefixProjection {I J : Type*} [Fintype I]
    (v : J → EuclideanSpace ℂ I) (n ell : ℕ) : SplitChainSpace I n ell →L[ℂ] SplitChainSpace I n ell :=
  (TensorProduct.assocIsometry ℂ (EuclideanSpace ℂ (Fin n → I))
    (EuclideanSpace ℂ (Fin ell → I)) (EuclideanSpace ℂ I)).conjStarAlgEquiv
    (TensorProduct.mapL
      (frameSpanProjection (fun j => tensorVector (v j) n ⊗ₜ[ℂ] tensorVector (v j) ell))
      (1:EuclideanSpace ℂ I →L[ℂ] _))

noncomputable def splitGlobalProjection {I J : Type*} [Fintype I]
    (v : J → EuclideanSpace ℂ I) (n ell : ℕ) : SplitChainSpace I n ell →L[ℂ] SplitChainSpace I n ell :=
  frameSpanProjection (fun j => tensorVector (v j) n ⊗ₜ[ℂ] (tensorVector (v j) ell ⊗ₜ[ℂ] v j))











end HKOT23.BHH

end


