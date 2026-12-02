-- Prove2me | Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
-- name    : HKOT23Verified_HKOT23TPEContraction
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:47:00.172566+00:00
-- url     : https://prove2.me/theorems/737fae8d-ca6c-5569-b969-d9e26fe37930
-- statement:
--   For all $d,k\in\mathbb N$, the map
--   $$U\longmapsto R_{d,k}(U)\in\mathcal L_{\mathbb C}(\mathbb C^{\mathcal M_{d,k}})$$
--   is continuous on $U(d)$, where $\mathcal M_{d,k}$ has $d^{2(k+1)}$ elements and $R_{d,k}$ is the paired-coordinate form of $U^{\otimes(k+1)}\otimes\overline U^{\otimes(k+1)}$.
--
--   This bundle supplies the proved continuity theorem used to integrate moment representations. It contains no new tensor-product-expander definition or contraction estimate.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23TPEContraction.lean, lines 126–140 (source module Solutions.HKOT23TPEContraction). BHH16, https://arxiv.org/pdf/1208.0692v4, Definition 1 and the moment operator (3); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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

namespace HKOT23













theorem unitaryMomentMap_continuous (d k : ℕ) : Continuous (unitaryMomentMap d k) := by
  have he (i j : Fin d) : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (U : Matrix (Fin d) (Fin d) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hmatrix : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      tpeMomentMatrix (k := k) (U : Matrix (Fin d) (Fin d) ℂ)) := by
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    simp only [tpeMomentMatrix,Matrix.of_apply]
    exact ((he _ _).mul (he _ _).star).mul
      (continuous_finsetProd _ (fun q _ => (he _ _).mul (he _ _).star))
  have hc := (Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  exact hc.comp hmatrix





end HKOT23

end


