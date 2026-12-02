-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_RegularityIndependence_proof_efef31d39b61
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:49:29.18515+00:00
-- url     : https://prove2.me/submissions/b37a5015-ccfc-4f3d-9623-5dad171bde6b

import Mathlib
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_1b.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogTwoXc
import Definitions.hex_af.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_MultAtHorizontalEqZero
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Theorems.hex_9e.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Inter_eval_ne_zero_of_dimOne_f8457492f4a3
import Theorems.hex_7f.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Inter_ptsIntegral_add_of_dimOne_cd9bf8d25634
import Theorems.hex_83.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Inter_cycR_eq_vertR_of_dimOne_68048616a4d8
import Theorems.hex_0e.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_AI_I2_recR_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter
namespace RegularityIndependence
theorem _root_.solution (h0 : ArithVarZeroStatement) (hFF : FibreFiniteStatement)
    (hPF : RegularityProductFormula.Statement) : RegularityIndependence.Statement := by
  intro K _ ι _ I P A s t hP hs ht
  obtain ⟨a, ha, hsa, hsP⟩ := id hs
  obtain ⟨b, hb, htb, htP⟩ := id ht
  have hab : b = a := funext fun k => by exact_mod_cast (hb k).symm.trans (ha k)
  subst hab
  have hφ : (fun (j : Fin 0) (z : (Σ k, ι k) → ℂ) => Real.log (((Fin.elim0 : Fin 0 → HermLine ι) j).h z)) =
      (Fin.elim0 : Fin 0 → ((Σ k, ι k) → ℂ) → ℝ) := funext fun j => j.elim0
  have hsplit : arInt P s A (Fin.elim0 : Fin 0 → HermLine ι) =
      ptsIntegral P (Fin.elim0 : Fin 0 → ((Σ k, ι k) → ℂ) → ℝ)
        (fun z => Real.log (‖eval z (map (Int.castRingHom ℂ) s)‖ / ‖eval z (map (Int.castRingHom ℂ) t)‖)) +
      arInt P t A (Fin.elim0 : Fin 0 → HermLine ι) := by
    unfold arInt
    rw [hφ]
    refine ptsIntegral_add_of_dimOne hFF hP _ fun z hz => ?_
    have hs0 := norm_ne_zero_iff.mpr (eval_ne_zero_of_dimOne h0 hP hs hz)
    have ht0 := norm_ne_zero_iff.mpr (eval_ne_zero_of_dimOne h0 hP ht hz)
    have hA := (A.pos z hz.1).ne'
    unfold logNorm
    rw [← Real.log_mul (div_ne_zero hs0 ht0) (div_ne_zero ht0 hA)]
    congr 1
    field_simp
  have hpf := hPF K ι P s t b hP hsa htb hsP htP
  rw [recR_eq, recR_eq, cycR_eq_vertR_of_dimOne h0 I hP hs, cycR_eq_vertR_of_dimOne h0 I hP ht, hsplit]
  linarith
end RegularityIndependence
end GroundTheory.Heights₂.Heights.Inter
