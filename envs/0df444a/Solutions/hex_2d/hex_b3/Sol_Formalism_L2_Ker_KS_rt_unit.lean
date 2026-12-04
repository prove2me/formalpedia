-- Prove2me | solution 1 for Formalism.L2.Ker.KS.rt_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:34.980658+00:00
-- url     : https://prove2.me/submissions/a96ef4b7-cdf7-4a44-9a65-85325b28c7d3

import Definitions.hex_b0.hex_dc.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapVal
import Definitions.hex_f8.hex_f8.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapDet
import Definitions.hex_92.hex_41.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapSplit
import Definitions.hex_27.hex_d1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LiftOneFormsToCompatibleApply
import Theorems.hex_05.hex_f7.Thm_Formalism_L2_Ker_KS_pi_unit
import Theorems.hex_71.hex_43.Thm_Formalism_L2_Ker_KS_rt_norm_pow
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_f1.hex_fe.Thm_Formalism_L2_Ker_classNumber_ne
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions
open Formalism.L2.Th1.H (stdLat pow4 imgLat relIdx IsIsom IsSelfDual)
variable {D : D7}
variable {γ₀ : IsoK D} (k : KapChoice γ₀)
namespace Formalism.L2.Ker.KS
theorem _root_.solution {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (q : ℕ) (hq : q.Prime) (hs : SplitK D q) (hqp : q ≠ p) :
    ‖ι (k.rt q)‖ = 1 := by
  have h := rt_norm_pow k ι q hq hs
  rw [pi_unit k _ q hq hs hqp, pi_unit k _ q hq hs hqp, div_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero (classNumber_ne D))).1 h
end Formalism.L2.Ker.KS
