-- Prove2me | Definitions.hex_29.hex_d4.Def_HKOT23Verified_HKOT23ActualSplitMixing
-- name    : HKOT23Verified_HKOT23ActualSplitMixing
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:55:41.348974+00:00
-- url     : https://prove2.me/theorems/29d4834b-ecee-52b5-ab08-1fc389de49df
-- statement:
--   For a qubit moment order $r=k+1$, divide a chain into blocks of lengths $n$, $\ell$, and one. Define the actual spectral ground operators of the suffix, prefix, and complete chain, transporting them to one explicitly associated tensor-product space and tensoring with the identity on idle blocks. The required Hilbert-space structures are included. These definitions alone impose no mixing estimate.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23ActualSplitMixing.lean. https://arxiv.org/pdf/1208.0692v4

import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_e1.hex_6d.Def_HKOT23Verified_HKOT23GroundChainCoordinates
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_fb.hex_74.Def_HKOT23Verified_HKOT23SplitWordIsometry
import Definitions.hex_74.hex_ff.Def_HKOT23Verified_HKOT23TensorGroundFrameBound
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
open scoped TensorProduct

namespace HKOT23.BHH

noncomputable local instance actualSplitNorm (I : Type*) [Fintype I] (n ell : ℕ) :
    NormedAddCommGroup (SplitChainSpace I n ell) := TensorProduct.instNormedAddCommGroup
noncomputable local instance actualSplitInner (I : Type*) [Fintype I] (n ell : ℕ) :
    InnerProductSpace ℂ (SplitChainSpace I n ell) := TensorProduct.instInnerProductSpace
noncomputable local instance actualSplitComplete (I : Type*) [Fintype I] (n ell : ℕ) :
    CompleteSpace (SplitChainSpace I n ell) := FiniteDimensional.complete ℂ _
noncomputable local instance actualSplitPairComplete (I K : Type*) [Fintype I] [Fintype K] :
    CompleteSpace (EuclideanSpace ℂ I ⊗[ℂ] EuclideanSpace ℂ K) := FiniteDimensional.complete ℂ _
noncomputable local instance actualSplitLeftComplete (I : Type*) [Fintype I] (n ell : ℕ) :
    CompleteSpace ((EuclideanSpace ℂ (Fin n → I) ⊗[ℂ] EuclideanSpace ℂ (Fin ell → I)) ⊗[ℂ]
      EuclideanSpace ℂ I) :=
  (TensorProduct.assocIsometry ℂ (EuclideanSpace ℂ (Fin n → I))
    (EuclideanSpace ℂ (Fin ell → I)) (EuclideanSpace ℂ I)).toIsometryEquiv.completeSpace_iff.mpr
      (actualSplitComplete I n ell)


noncomputable def chainGroundOperator (b : ℕ) (hb : 2 ≤ b) (k : ℕ) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ))
    (section5_reindex_hom (momentChainEquiv 2 k b) (localGroundProjection hb k))



/-- Actual ground operator of the last ell+1 sites, with the first n
sites idle, expressed in the three source blocks. -/
noncomputable def actualSplitLocalGround (n ell : ℕ) (h : 2 ≤ ell+1) (k : ℕ) :
    SplitChainSpace ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2)) n ell →L[ℂ]
      SplitChainSpace ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2)) n ell :=
  TensorProduct.mapL
    (1:EuclideanSpace ℂ (Fin n → ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Fin n → ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2))))
    ((suffixWordJoin _ ell).conjStarAlgEquiv.symm (chainGroundOperator (ell+1) h k))

noncomputable def actualSplitPrefixGround (n ell : ℕ) (h : 2 ≤ n+ell) (k : ℕ) :=
  (TensorProduct.assocIsometry ℂ
    (EuclideanSpace ℂ (Fin n → ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2))))
    (EuclideanSpace ℂ (Fin ell → ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2))))
    (EuclideanSpace ℂ ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2)))).conjStarAlgEquiv
    (TensorProduct.mapL (tensorBlockGround n ell h k) (1:EuclideanSpace ℂ
      ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2)) →L[ℂ]
        EuclideanSpace ℂ ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2))))

noncomputable def actualSplitGlobalGround (n ell : ℕ) (h : 2 ≤ n+(ell+1)) (k : ℕ) :=
  (splitWordJoin _ n ell).conjStarAlgEquiv.symm (chainGroundOperator (n+(ell+1)) h k)









end HKOT23.BHH

end


