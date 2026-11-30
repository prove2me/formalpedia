-- Prove2me | solution 1 for GlobalTheory.MomOne.MulSeries.logS_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:31:52.510652+00:00
-- url     : https://prove2.me/submissions/6cbbc4dd-37f8-4fa2-a696-28954dd89143

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Theorems.hex_75.hex_ca.Thm_GlobalTheory_MomOne_MulSeries_hasSubst_mulS
import Theorems.hex_08.hex_f4.Thm_GlobalTheory_MomOne_MulSeries_ode_unique
import Theorems.hex_23.hex_1f.Thm_GlobalTheory_MomOne_MulSeries_DT_logS
import Theorems.hex_38.hex_4d.Thm_GlobalTheory_MomOne_MulSeries_DT_subst_mulS
import Theorems.hex_1c.hex_5a.Thm_GlobalTheory_MomOne_MulSeries_constantCoeff_subst_mulS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.MulSeries
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.MulSeries
theorem _root_.solution (a : ℤ_[q]) :
    (logS : ℂ_[q]⟦X⟧).subst (mulS a : ℂ_[q]⟦X⟧) = C (zc a) * logS := by
  have hs := hasSubst_mulS a
  have h0 : constantCoeff (logS : ℂ_[q]⟦X⟧) = 0 := by simp [logS]
  refine ode_unique 0 (C (zc a)) ?_ ?_ ?_
  · rw [DT_subst_mulS, DT_logS, ← coe_substAlgHom hs]; simp
  · have := DT_logS (q := q)
    unfold DT at this ⊢
    rw [Derivation.leibniz, derivative_C]
    simp only [smul_eq_mul, mul_zero, add_zero, map_zero, zero_mul, zero_add]
    linear_combination (C (zc a)) * this
  · rw [constantCoeff_subst_mulS a h0, map_mul, h0, mul_zero]
end GlobalTheory.MomOne.MulSeries
