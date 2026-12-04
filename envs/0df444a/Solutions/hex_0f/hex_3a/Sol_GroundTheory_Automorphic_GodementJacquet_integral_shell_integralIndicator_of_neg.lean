-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integral_shell_integralIndicator_of_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:38:01.681147+00:00
-- url     : https://prove2.me/submissions/b305bfef-2407-47ef-95b9-cb2fdba77509

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
import Theorems.hex_e1.hex_f0.Thm_GroundTheory_Automorphic_GodementJacquet_mem_integralMatrixSet
import Theorems.hex_b3.hex_1a.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_nonneg_of_integral
import Theorems.hex_3e.hex_3d.Thm_GroundTheory_Automorphic_GodementJacquet_measurableSet_shell


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ : Measure (GL (Fin n) F))
    (f : GL (Fin n) F → ℂ) (s : ℂ) {k : ℤ} (hk : k < 0) :
    ∫ g in {g : GL (Fin n) F | ordDet g = k},
        integralIndicator F n (g : Matrix (Fin n) (Fin n) F) * f g * detPow g s ∂μ = 0 := by
  rw [← integral_indicator (measurableSet_shell _)]
  have : ({g : GL (Fin n) F | ordDet g = k}.indicator fun g =>
      integralIndicator F n (g : Matrix (Fin n) (Fin n) F) * f g * detPow g s) = fun _ => 0 := by
    funext g
    by_cases hg : ordDet g = k
    · rw [Set.indicator_of_mem (show g ∈ {g : GL (Fin n) F | ordDet g = k} from hg), integralIndicator,
        Set.indicator_of_notMem, zero_mul, zero_mul]
      intro h
      have := ordDet_nonneg_of_integral (mem_integralMatrixSet.1 h)
      omega
    · exact Set.indicator_of_notMem (show g ∉ {g : GL (Fin n) F | ordDet g = k} from hg) _
  rw [this, integral_zero]
end GroundTheory.Automorphic.GodementJacquet
