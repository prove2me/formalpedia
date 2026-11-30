-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:37:58.350199+00:00
-- url     : https://prove2.me/submissions/79ec5414-b772-4c2c-919d-33e8853a33b2

import Definitions.hex_21.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjBCompl
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Theorems.hex_f4.hex_0d.Thm_ReciprocityTheory_AnForm_R_WData_pi_closed
import Theorems.hex_ce.hex_71.Thm_ReciprocityTheory_AnForm_R_WData_lift_val
import Theorems.hex_ba.hex_d5.Thm_ReciprocityTheory_AnForm_R_chartCoord_overlap
import Theorems.hex_9a.hex_81.Thm_ReciprocityTheory_AnForm_R_val_restrict
import Theorems.hex_84.hex_9e.Thm_ReciprocityTheory_AnForm_R_val_ringHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)
namespace ReciprocityTheory.AnForm.R.WData
theorem _root_.solution (c c' : w.Idx) (x : w.M) (hx : x ∈ w.src c ∩ w.src c') :
    SameOrbit (fun q => eval (w.coord c x) (w.lift c q)) (fun q => eval (w.coord c' x) (w.lift c' q)) := by
  have := w.lft
  have hpp : w.π.base x.1 ∈ (chartOpen hP c.1).1 ⊓ (chartOpen hP c'.1).1 :=
    ⟨w.pi_mem c x hx.1, w.pi_mem c' x hx.2⟩
  obtain ⟨φ, hφ⟩ := val_ringHom (toSpecC hP) _ _ hpp (w.pi_closed x)
  have key : ∀ q, eval (w.coord c x) (w.lift c q) * eval (w.coord c' x) (w.lift c' ⟨q.1, c.1 q.1⟩) =
      eval (w.coord c' x) (w.lift c' q) := by
    intro q
    rw [w.lift_val c x hx.1, w.lift_val c' x hx.2, w.lift_val c' x hx.2]
    have e := congrArg φ (chartCoord_overlap hP c.1 c'.1 q)
    rw [map_mul, hφ, hφ, hφ, val_restrict, val_restrict, val_restrict] at e
    exact e
  have one' : ∀ k, eval (w.coord c' x) (w.lift c' ⟨k, c'.1 k⟩) = 1 := fun k => by simp [lift]
  have hd : ∀ k, eval (w.coord c' x) (w.lift c' ⟨k, c.1 k⟩) ≠ 0 := by
    intro k h0
    have e := key ⟨k, c'.1 k⟩
    rw [h0, mul_zero, one' k] at e
    exact zero_ne_one e
  refine ⟨fun k => (eval (w.coord c' x) (w.lift c' ⟨k, c.1 k⟩))⁻¹, fun k => inv_ne_zero (hd k),
    funext fun q => ?_⟩
  show eval (w.coord c x) (w.lift c q) =
    (eval (w.coord c' x) (w.lift c' ⟨q.1, c.1 q.1⟩))⁻¹ * eval (w.coord c' x) (w.lift c' q)
  rw [eq_inv_mul_iff_mul_eq₀ (hd q.1), mul_comm]
  exact key q
end ReciprocityTheory.AnForm.R.WData
