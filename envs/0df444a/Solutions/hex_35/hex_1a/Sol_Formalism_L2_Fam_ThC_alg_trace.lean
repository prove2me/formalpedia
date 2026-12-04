-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.alg_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:15:05.803192+00:00
-- url     : https://prove2.me/submissions/319e04af-d9f1-42da-be92-c349e9b988f7

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
import Theorems.hex_cc.hex_fc.Thm_Formalism_L2_Fam_ThC_alg_trace_gen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V W : HSp D}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (z : AE D) : algebraMap (AF D.host.F) (AE D) (Algebra.trace (AF D.host.F) (AE D) z) = z + cA D z := by
  refine alg_trace_gen D.sp.cm.sig (fun e => ?_) z
  obtain ⟨t, ht⟩ := (D.sp.cm.fixed (e + star e)).1 (by rw [star_add, star_star, add_comm])
  have h1 : Algebra.trace D.host.F D.host.E (star e) = Algebra.trace D.host.F D.host.E e :=
    Algebra.trace_eq_of_algEquiv (AlgEquiv.ofBijective D.sp.cm.sig star_involutive.bijective) e
  have h2 := congrArg (Algebra.trace D.host.F D.host.E) ht
  rw [Algebra.trace_algebraMap, D.sp.cm.deg2, LinearMap.map_add, h1, two_smul, ← two_mul, ← two_mul] at h2
  rw [← mul_left_cancel₀ two_ne_zero h2]
  exact ht
end Formalism.L2.Fam.ThC
