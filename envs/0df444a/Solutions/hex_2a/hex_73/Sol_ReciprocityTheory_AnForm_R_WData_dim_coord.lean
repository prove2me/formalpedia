-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.dim_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:24:21.87845+00:00
-- url     : https://prove2.me/submissions/981acb2e-4288-4b95-ac08-e58ec1824753

import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_2c.hex_92.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_RingKrullDimLocRingEqOfMinimalPrime
import Definitions.hex_07.hex_ae.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NeZeroOfSpanEqMaximalIdeal
import Theorems.hex_c7.hex_ce.Thm_ReciprocityTheory_AnForm_R_WData_ringKrullDim_stalk
import Theorems.hex_2f.hex_82.Thm_ReciprocityTheory_AnForm_R_AffPres_ringKrullDim_stalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory IsLocalRing
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
namespace ReciprocityTheory.AnForm.R
namespace WData
theorem _root_.solution (w : WData P D hP) {e : ℕ}
    (he : ∀ x : w.M, ringKrullDim (w.W.presheaf.stalk x.1) = e) (c : w.Idx) (x : w.M)
    (hx : x ∈ w.src c) : ringKrullDim (locRing (w.pres c.1 c.2).K (w.coord c x)) = e := by
  have h1 : w.coord c x = (w.pres c.1 c.2).coord x.1 hx := by
    unfold WData.coord
    exact dif_pos hx
  rw [h1, ← (w.pres c.1 c.2).ringKrullDim_stalk x.1 hx x.2]
  exact he x
end WData
end ReciprocityTheory.AnForm.R
