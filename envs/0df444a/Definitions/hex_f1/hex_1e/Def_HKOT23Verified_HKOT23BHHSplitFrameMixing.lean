-- Prove2me | Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
-- name    : HKOT23Verified_HKOT23BHHSplitFrameMixing
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:49:51.651149+00:00
-- url     : https://prove2.me/theorems/f11ef067-1cee-5c89-a8af-54e1a2a57983
-- statement:
--   On blocks of lengths $n,\ell,1$, define the suffix frame sum tensored with identity, the prefix frame sum tensored with identity, and the global frame sum. The entries are built from tensor powers of one common family of local vectors. All three are expressed in the same explicitly associated Hilbert space, matching the three operators in BHH16 equation (73).
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23BHHSplitFrameMixing.lean. https://arxiv.org/pdf/1208.0692v4

import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator

namespace HKOT23.BHH
open InnerProductSpace

abbrev SplitChainSpace (I : Type*) [Fintype I] (n ell : ℕ) :=
  EuclideanSpace ℂ (Fin n → I) ⊗[ℂ]
    (EuclideanSpace ℂ (Fin ell → I) ⊗[ℂ] EuclideanSpace ℂ I)

noncomputable local instance splitChainNormed (I : Type*) [Fintype I] (n ell : ℕ) :
    NormedAddCommGroup (SplitChainSpace I n ell) :=
  TensorProduct.instNormedAddCommGroup

noncomputable local instance splitChainInner (I : Type*) [Fintype I] (n ell : ℕ) :
    InnerProductSpace ℂ (SplitChainSpace I n ell) := TensorProduct.instInnerProductSpace



noncomputable local instance splitChainComplete (I : Type*) [Fintype I] (n ell : ℕ) :
    CompleteSpace (SplitChainSpace I n ell) := FiniteDimensional.complete ℂ _



/-- The first operator `I_A1 ⊗ X_(ell+1)` in BHH16 (73),
written in its split tensor coordinates. -/
noncomputable def splitLocalFrame {I J : Type*} [Fintype I] [Fintype J]
    (v : J → EuclideanSpace ℂ I) (n ell : ℕ) :
    SplitChainSpace I n ell →L[ℂ] SplitChainSpace I n ell :=
  ∑ j,TensorProduct.mapL (1:EuclideanSpace ℂ (Fin n → I) →L[ℂ] _)
    (TensorProduct.mapL (rankOne ℂ (tensorVector (v j) ell) (tensorVector (v j) ell))
      (rankOne ℂ (v j) (v j)))

/-- The second operator `X_(m-1) ⊗ I_B` in BHH16 (73). -/
noncomputable def splitPrefixFrame {I J : Type*} [Fintype I] [Fintype J]
    (v : J → EuclideanSpace ℂ I) (n ell : ℕ) :
    SplitChainSpace I n ell →L[ℂ] SplitChainSpace I n ell :=
  ∑ j,TensorProduct.mapL (rankOne ℂ (tensorVector (v j) n) (tensorVector (v j) n))
    (TensorProduct.mapL (rankOne ℂ (tensorVector (v j) ell) (tensorVector (v j) ell))
      (1:EuclideanSpace ℂ I →L[ℂ] _))

/-- The third operator `X_m` in BHH16 (73). -/
noncomputable def splitGlobalFrame {I J : Type*} [Fintype I] [Fintype J]
    (v : J → EuclideanSpace ℂ I) (n ell : ℕ) :
    SplitChainSpace I n ell →L[ℂ] SplitChainSpace I n ell :=
  ∑ j,TensorProduct.mapL (rankOne ℂ (tensorVector (v j) n) (tensorVector (v j) n))
    (TensorProduct.mapL (rankOne ℂ (tensorVector (v j) ell) (tensorVector (v j) ell))
      (rankOne ℂ (v j) (v j)))









end HKOT23.BHH

end


