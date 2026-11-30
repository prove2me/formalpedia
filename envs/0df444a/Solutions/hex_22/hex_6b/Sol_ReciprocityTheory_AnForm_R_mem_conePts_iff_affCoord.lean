-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.mem_conePts_iff_affCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:41:45.873506+00:00
-- url     : https://prove2.me/submissions/88c92c4d-4bf4-4152-b4ed-236b491a7bb1

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Theorems.hex_c1.hex_df.Thm_ReciprocityTheory_AnForm_R_mem_conePts_iff_chartIdeal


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
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (hD : IsMultiHomogIdeal D) (p : (k : K) → ι k)
    (z : (Σ k, ι k) → ℂ) (hz : ∀ k, z ⟨k, p k⟩ ≠ 0) :
    z ∈ conePts D ↔ ∀ f ∈ D, eval (affCoord p z) f = 0 := by
  rw [mem_conePts_iff_chartIdeal hD p z hz]
  refine ⟨fun h f hf => h f (Ideal.mem_sup_left hf), fun h => ?_⟩
  have hle : chartIdeal D p ≤ RingHom.ker (eval (affCoord p z)) := by
    refine sup_le (fun f hf => h f hf) ?_
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, MvPolynomial.eval_X, map_one, sub_eq_zero]
    exact div_self (hz k)
  exact fun g hg => hle hg
end ReciprocityTheory.AnForm.R
