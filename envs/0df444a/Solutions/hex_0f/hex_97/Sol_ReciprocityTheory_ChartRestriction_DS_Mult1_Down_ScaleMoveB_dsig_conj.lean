-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.Down.ScaleMoveB.dsig_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:52:33.723971+00:00
-- url     : https://prove2.me/submissions/15f77f3c-a347-4fc3-a5b4-d900aae3237b

import Definitions.hex_f9.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_BesselIsometryScalar
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_e9.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_JScaleMoveB
import Theorems.hex_4f.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_cast_smul
import Theorems.hex_cb.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_exp_mem
import Theorems.hex_a1.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gv_inv_mem
import Theorems.hex_b2.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.Down ReciprocityTheory.ChartRestriction.DS.Mult1.Down.ScaleMoveB
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.Down.ScaleMoveB
theorem _root_.solution {σ : Mat k r → (H →L[ℂ] H)} (hσ : Formalism.MainNotions.S.IsURepOn (GV k r) σ) {t : Mat k r}
    (ht : t ∈ GV k r) {X : Mat k r} (hX : Formalism.MainNotions.S.InLieHpk k r X) (u : H) :
    Formalism.MainNotions.S.dsig (k := k) (r := r) σ X (σ t u) = σ t (Formalism.MainNotions.S.dsig (k := k) (r := r) σ (t⁻¹ * X * t) u) := by
  have hti := gv_inv_mem ht
  have hu : IsUnit t := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (gv_mul_inv ht))
  have hfun : (fun s : ℝ => σ (NormedSpace.exp ((s : ℂ) • X)) (σ t u)) =
      fun s : ℝ => σ t (σ (NormedSpace.exp ((s : ℂ) • (t⁻¹ * X * t))) u) := by
    funext s
    have hE : NormedSpace.exp ((s : ℂ) • X) ∈ GV k r := by rw [cast_smul]; exact exp_mem hX s
    have hconj : (s : ℂ) • (t⁻¹ * X * t) = t⁻¹ * ((s : ℂ) • X) * t := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hconj, Matrix.exp_conj' _ _ hu]
    have h1 : σ (NormedSpace.exp ((s : ℂ) • X)) (σ t u) = σ (NormedSpace.exp ((s : ℂ) • X) * t) u := by
      rw [hσ.1.2 _ hE _ ht]; rfl
    have h2 : σ t (σ (t⁻¹ * NormedSpace.exp ((s : ℂ) • X) * t) u) =
        σ (t * (t⁻¹ * NormedSpace.exp ((s : ℂ) • X) * t)) u := by
      rw [hσ.1.2 _ ht _ (gv_mul (gv_mul hti hE) ht)]; rfl
    rw [h1, h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gv_mul_inv ht, Matrix.one_mul]
  unfold Formalism.MainNotions.S.dsig
  rw [hfun]
  set f := fun s : ℝ => σ (NormedSpace.exp ((s : ℂ) • (t⁻¹ * X * t))) u with hf
  by_cases hd : DifferentiableAt ℝ f 0
  · exact (((σ t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd.hasDerivAt).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun s => σ t (f s)) 0 := by
      intro hd'
      apply hd
      have hinv : ∀ y : H, σ t⁻¹ (σ t y) = y := fun y => by
        rw [← ContinuousLinearMap.comp_apply, ← hσ.1.2 _ hti _ ht, gv_inv_mul ht, hσ.1.1]; rfl
      have : f = fun s => σ t⁻¹ (σ t (f s)) := by funext s; rw [hinv]
      rw [this]
      exact ((σ t⁻¹).restrictScalars ℝ).differentiableAt.comp (0 : ℝ) hd'
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, map_zero]
end ReciprocityTheory.ChartRestriction.DS.Mult1.Down.ScaleMoveB
