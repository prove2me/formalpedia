-- Prove2me | solution 1 for GlobalTheory.Honda.htSmallTo_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:06:59.163679+00:00
-- url     : https://prove2.me/submissions/124aedd3-a13e-4f2d-b4f1-51f4f9932f05

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_0b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicationSeriesUnitCoeffNormLe
import Theorems.hex_af.hex_73.Thm_GlobalTheory_Honda_htform_norm_sum_le
import Theorems.hex_cf.hex_66.Thm_GlobalTheory_Honda_htSmallTo_zero_iff
import Theorems.hex_b2.hex_13.Thm_GlobalTheory_Honda_htSmallTo_pow
import Theorems.hex_9c.hex_f4.Thm_GlobalTheory_Honda_htform_coeff_subst
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Honda
open PowerSeries
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.Honda
theorem _root_.solution {A v : K⟦X⟧} (hA : CoefLe 1 A) (hv : CoefLe 1 v) (h0 : constantCoeff v = 0) :
    HtSmallTo 0 (A.subst v) := by
  rw [htSmallTo_zero_iff]
  intro n
  rw [htform_coeff_subst A v h0]
  apply htform_norm_sum_le
  intro d _
  rw [norm_mul]
  exact mul_le_one₀ (hA d) (norm_nonneg _) ((htSmallTo_pow ((htSmallTo_zero_iff v).2 hv) d).1 n)
end GlobalTheory.Honda
