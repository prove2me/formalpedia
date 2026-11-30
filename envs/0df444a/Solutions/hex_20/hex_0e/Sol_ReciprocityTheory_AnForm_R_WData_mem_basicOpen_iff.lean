-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.mem_basicOpen_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:21:26.379165+00:00
-- url     : https://prove2.me/submissions/bfa06ad0-c72a-4958-93d9-66764e5f5389

import Definitions.hex_21.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjBCompl
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Theorems.hex_96.hex_78.Thm_ReciprocityTheory_AnForm_R_WData_coord_of_mem
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_AnForm_R_AffPres_mem_basicOpen_secHom_iff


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
theorem _root_.solution (c : w.Idx) (x : w.M) (hx : x ∈ w.src c) (f : MvPolynomial (Fin (w.pres c.1 c.2).n) ℂ) :
    x.1 ∈ w.W.basicOpen ((w.pres c.1 c.2).secHom f) ↔ eval (w.coord c x) f ≠ 0 := by
  rw [(w.pres c.1 c.2).mem_basicOpen_secHom_iff x.1 hx f, (w.pres c.1 c.2).ptOf_eq_ptIdeal x.1 hx x.2,
    ptIdeal, RingHom.mem_ker, w.coord_of_mem c x hx]
end ReciprocityTheory.AnForm.R.WData
