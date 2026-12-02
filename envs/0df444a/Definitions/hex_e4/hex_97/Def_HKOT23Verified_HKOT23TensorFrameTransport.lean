-- Prove2me | Definitions.hex_e4.hex_97.Def_HKOT23Verified_HKOT23TensorFrameTransport
-- name    : HKOT23Verified_HKOT23TensorFrameTransport
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:47:05.193915+00:00
-- url     : https://prove2.me/theorems/e497c91d-2f0e-5612-8bf7-5645691ccc03
-- statement:
--   Let $I$ be a finite coordinate set and $n,m\in\mathbb N$. This bundle supplies the local normed additive group, complex inner-product-space, and complete-space instances on
--   $$\mathbb C^{I^n}\otimes_{\mathbb C}\mathbb C^{I^m},$$
--   where $I^s=\operatorname{Fin}(s)\to I$ and each coefficient space has its Euclidean inner product. Completeness follows from finite dimensionality.
--
--   These are the analytic instances required to transport frame operators across two tensor blocks. No new transport map or frame bound is defined in this bundle.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23TensorFrameTransport.lean, lines 61–71 (source module Solutions.HKOT23TensorFrameTransport). BHH16, https://arxiv.org/pdf/1208.0692v4, tensor-frame argument (73)–(74); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH
open InnerProductSpace











noncomputable local instance frameWordTensorNorm (I : Type*) [Fintype I] (n m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℂ (Fin n → I) ⊗[ℂ] EuclideanSpace ℂ (Fin m → I)) :=
  TensorProduct.instNormedAddCommGroup

noncomputable local instance frameWordTensorInner (I : Type*) [Fintype I] (n m : ℕ) :
    InnerProductSpace ℂ (EuclideanSpace ℂ (Fin n → I) ⊗[ℂ] EuclideanSpace ℂ (Fin m → I)) :=
  TensorProduct.instInnerProductSpace

noncomputable local instance frameWordTensorComplete (I : Type*) [Fintype I] (n m : ℕ) :
    CompleteSpace (EuclideanSpace ℂ (Fin n → I) ⊗[ℂ] EuclideanSpace ℂ (Fin m → I)) :=
  FiniteDimensional.complete ℂ _



end HKOT23.BHH

end


