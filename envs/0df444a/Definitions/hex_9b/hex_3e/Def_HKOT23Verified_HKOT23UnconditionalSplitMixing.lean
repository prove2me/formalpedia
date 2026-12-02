-- Prove2me | Definitions.hex_9b.hex_3e.Def_HKOT23Verified_HKOT23UnconditionalSplitMixing
-- name    : HKOT23Verified_HKOT23UnconditionalSplitMixing
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:36.233453+00:00
-- url     : https://prove2.me/theorems/9b3eb77a-381d-53e1-ac41-541f328b5918
-- statement:
--   For finite local coordinates and block lengths $n,\ell$, provide the norm and complex inner product on the three-block coefficient space. The accompanying mixing theorem specializes this setting to permutation vectors; this bundle contains the required ambient structures, rather than a postulated mixing property.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23UnconditionalSplitMixing.lean. https://arxiv.org/pdf/1208.0692v4

import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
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

noncomputable local instance unconditionalSplitNorm (I : Type*) [Fintype I] (n ell : ℕ) :
    NormedAddCommGroup (SplitChainSpace I n ell) := TensorProduct.instNormedAddCommGroup

noncomputable local instance unconditionalSplitInner (I : Type*) [Fintype I] (n ell : ℕ) :
    InnerProductSpace ℂ (SplitChainSpace I n ell) := TensorProduct.instInnerProductSpace







end HKOT23.BHH

end


