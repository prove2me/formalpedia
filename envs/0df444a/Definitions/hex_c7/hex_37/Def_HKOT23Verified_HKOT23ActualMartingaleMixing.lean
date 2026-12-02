-- Prove2me | Definitions.hex_c7.hex_37.Def_HKOT23Verified_HKOT23ActualMartingaleMixing
-- name    : HKOT23Verified_HKOT23ActualMartingaleMixing
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:29.275632+00:00
-- url     : https://prove2.me/theorems/c7376a56-e783-552d-8a52-f1addf7b0578
-- statement:
--   Let $I$ be a finite local coordinate set and let $n,\ell\in\mathbb N$. This bundle supplies the tensor-product normed additive group and complex inner-product-space instances on
--   $$\operatorname{SplitChainSpace}(I,n,\ell)=\mathbb C^{I^n}\otimes\bigl(\mathbb C^{I^\ell}\otimes\mathbb C^I\bigr),$$
--   where $I^s$ denotes the words $\operatorname{Fin}(s)\to I$ and every coefficient space has its Euclidean norm.
--
--   These are local Hilbert-space instances used by the actual martingale mixing proof. The bundle contains no new mixing estimate.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23ActualMartingaleMixing.lean, lines 27–30 (source module Solutions.HKOT23ActualMartingaleMixing). HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; BHH16, https://arxiv.org/pdf/1208.0692v4, three-block coordinates for the martingale argument.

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
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped TensorProduct

namespace HKOT23.BHH



noncomputable local instance martingaleSplitNorm (I : Type*) [Fintype I] (n ell : ℕ) :
    NormedAddCommGroup (SplitChainSpace I n ell) := TensorProduct.instNormedAddCommGroup
noncomputable local instance martingaleSplitInner (I : Type*) [Fintype I] (n ell : ℕ) :
    InnerProductSpace ℂ (SplitChainSpace I n ell) := TensorProduct.instInnerProductSpace




end HKOT23.BHH

end


