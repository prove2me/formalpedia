-- Prove2me | Definitions.hex_fb.hex_74.Def_HKOT23Verified_HKOT23SplitWordIsometry
-- name    : HKOT23Verified_HKOT23SplitWordIsometry
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:33.063068+00:00
-- url     : https://prove2.me/theorems/fb743a10-3513-5f48-b2b1-7328a0ff17a1
-- statement:
--   For a finite coordinate set $I$, define the singleton-word isometry $\mathbb C^I\simeq\mathbb C^{I^1}$. For $\ell,n\in\mathbb N$, define the consecutive-coordinate joins
--   $$\mathbb C^{I^\ell}\otimes\mathbb C^I\simeq\mathbb C^{I^{\ell+1}},\qquad \mathbb C^{I^n}\otimes(\mathbb C^{I^\ell}\otimes\mathbb C^I)\simeq\mathbb C^{I^{n+(\ell+1)}}.$$
--   All maps are complex linear isometric equivalences. The overlap block precedes the final one-site factor, and the prefix block precedes both; joining is through the existing ordered word-tensor coordinate map.
--
--   The bundle includes the local normed-group instance needed for the split tensor space. These maps transport the three-block frame argument into consecutive chain coordinates.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23SplitWordIsometry.lean, lines 10–45 (source module Solutions.HKOT23SplitWordIsometry). BHH16, https://arxiv.org/pdf/1208.0692v4, three-block coordinates in (73)–(74); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_b0.hex_c7.Def_HKOT23Verified_HKOT23WordTensorCoordinates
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
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH

noncomputable def singletonWordIsometry (I : Type*) [Fintype I] :
    EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1 → I) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.funUnique (Fin 1) I).symm



noncomputable local instance splitWordNorm (I : Type*) [Fintype I] (n ell : ℕ) :
    NormedAddCommGroup (SplitChainSpace I n ell) := TensorProduct.instNormedAddCommGroup



/-- Join the overlap block and last site in their physical order. -/
noncomputable def suffixWordJoin (I : Type*) [Fintype I] [DecidableEq I] (ell : ℕ) :
    (EuclideanSpace ℂ (Fin ell → I) ⊗[ℂ] EuclideanSpace ℂ I) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (ell+1) → I) :=
  (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ _) (singletonWordIsometry I)).trans
    (wordTensorJoin ell 1)



/-- The source three-block coordinate map, including the final one-site
factor, into one consecutive coefficient word. -/
noncomputable def splitWordJoin (I : Type*) [Fintype I] [DecidableEq I] (n ell : ℕ) :
    SplitChainSpace I n ell ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+(ell+1)) → I) :=
  (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ _) (suffixWordJoin I ell)).trans
    (wordTensorJoin n (ell+1))



end HKOT23.BHH

end


