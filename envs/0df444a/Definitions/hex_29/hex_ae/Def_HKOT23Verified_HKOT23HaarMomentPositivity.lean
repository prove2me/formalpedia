-- Prove2me | Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
-- name    : HKOT23Verified_HKOT23HaarMomentPositivity
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:47:01.017042+00:00
-- url     : https://prove2.me/theorems/29aef9e0-8469-5eda-8d91-af073e08843d
-- statement:
--   For dimension $d$ and moment index $k$, put $r=k+1$ and let $R_{d,k}(U)$ denote $U^{\otimes r}\otimes\overline U^{\otimes r}$ in paired coordinates. Define the canonical Haar moment matrix by taking the matrix of the averaged continuous linear operator,
--   $$M_{d,k}=\operatorname{Mat}\left(\int_{U(d)}R_{d,k}(U)\,dH_d(U)\right).$$
--   The matrix acts on the paired index set of cardinality $d^{2r}$. The bundle also proves that the underlying moment-matrix construction respects conjugate transpose and that $R_{d,k}(U^{-1})=R_{d,k}(U)^*$.
--
--   These definitions and embedded algebraic lemmas support the separate self-adjointness, projection, and positivity arguments for Haar moments.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23HaarMomentPositivity.lean, lines 10–64 (source module Solutions.HKOT23HaarMomentPositivity). BHH16, https://arxiv.org/pdf/1208.0692v4, Definition 1, (3), and Lemmas 16–17; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23

theorem tpeMomentMatrix_conjTranspose {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    tpeMomentMatrix (k := k) A.conjTranspose=(tpeMomentMatrix (k := k) A).conjTranspose := by
  ext x y
  simp only [tpeMomentMatrix,Matrix.of_apply,Matrix.conjTranspose_apply,star_mul,
    star_prod,star_star]
  rw [show (∏ q : Fin k, star (A (y.2.1 q) (x.2.1 q))*A (y.2.2 q) (x.2.2 q))=
      ∏ q : Fin k,A (y.2.2 q) (x.2.2 q)*star (A (y.2.1 q) (x.2.1 q)) by
    apply Finset.prod_congr rfl; intro q _; ring]
  ring

theorem unitaryMomentMap_inv (d k : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryMomentMap d k U⁻¹=star (unitaryMomentMap d k U) := by
  unfold unitaryMomentMap
  let F := Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ)
  calc
    _ = F (star (tpeMomentMatrix (k := k) U.val)) := by
      apply congrArg F
      change tpeMomentMatrix (k := k) U.val.conjTranspose=(tpeMomentMatrix U.val).conjTranspose
      exact tpeMomentMatrix_conjTranspose U.val
    _ = _ := F.map_star' _

namespace BHH





/-- Matrix presentation of the canonical Haar moment projection, for the
local-Hamiltonian analysis of BHH16 Lemmas 16--17. -/
noncomputable def canonicalHaarMomentMatrix (d k : ℕ) :
    Matrix (MomentIndex d k) (MomentIndex d k) ℂ :=
  (Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ)).symm
    (averagedMoment d k (QAlgorithms.Schur.unitaryHaar d))







end BHH
end HKOT23

end


