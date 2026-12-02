-- Prove2me | Definitions.hex_b0.hex_c7.Def_HKOT23Verified_HKOT23WordTensorCoordinates
-- name    : HKOT23Verified_HKOT23WordTensorCoordinates
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:26.961987+00:00
-- url     : https://prove2.me/theorems/b0c775bb-eef6-5e80-9175-c15be4a2c9a9
-- statement:
--   For a finite decidable coordinate set $I$ and $n,m\in\mathbb N$, define the complex linear isometric equivalence
--   $$J_{n,m}:\mathbb C^{I^n}\otimes\mathbb C^{I^m}\simeq\mathbb C^{I^{n+m}}.$$
--   It sends the tensor of basis words $x$ and $y$ to their concatenation, with the $n$ prefix coordinates followed by the $m$ suffix coordinates, using $\operatorname{Fin.append}$.
--
--   The bundle also includes the local tensor-product normed-group instance. This explicit order preserves the physical chain when transporting operators between word coefficients and tensor factors.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23WordTensorCoordinates.lean, lines 10–25 (source module Solutions.HKOT23WordTensorCoordinates). BHH16, https://arxiv.org/pdf/1208.0692v4, chain tensor-coordinate identifications (59), (73)–(74); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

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

noncomputable local instance wordTensorNorm (I : Type*) [Fintype I] (n m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℂ (Fin n → I) ⊗[ℂ] EuclideanSpace ℂ (Fin m → I)) :=
  TensorProduct.instNormedAddCommGroup



/-- The unitary coordinate identification joining consecutive tensor
blocks. The wire order is fixed by Fin.append, rather than by a cardinality
choice that could silently permute the chain. -/
noncomputable def wordTensorJoin {I : Type*} [Fintype I] [DecidableEq I] (n m : ℕ) :
    (EuclideanSpace ℂ (Fin n → I) ⊗[ℂ] EuclideanSpace ℂ (Fin m → I)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n+m) → I) :=
  (((EuclideanSpace.basisFun (Fin n → I) ℂ).tensorProduct
    (EuclideanSpace.basisFun (Fin m → I) ℂ)).reindex (Fin.appendEquiv n m)).repr





end HKOT23.BHH

end


