-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_birational_yr_cab239f200c0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:07:08.797276+00:00
-- url     : https://prove2.me/submissions/0d910389-267f-4883-a04b-a5aa0d0f3fbe

import Mathlib
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Theorems.hex_5b.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_mem_fnField_98198eb79fbe
import Theorems.hex_ba.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_coe_aeval_yr_homog_8edc3fca2ab9
import Theorems.hex_05.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_prod_inv_ne_zero_1d7ec24f9606
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionLatticeFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (c0 : ∀ k, ι k) (hc0 : ∀ k, y ⟨k, c0 k⟩ ≠ 0)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionLatticeFinite
theorem _root_.solution : Birational (yr y c0 hc0) := by
  rintro ⟨s, hs⟩
  obtain ⟨d, g, h, hg, hh, hh0, hgs⟩ := (mem_fnField y).mp hs
  refine ⟨d, g, h, hg, hh, ?_, ?_⟩
  · intro h0
    have h1 : ((aeval (yr y c0 hc0) h : fnField y) : Ω) = 0 := by rw [h0]; rfl
    rw [coe_aeval_yr_homog y c0 hc0 hh] at h1
    exact hh0 ((mul_eq_zero.mp h1).resolve_left (prod_inv_ne_zero y c0 hc0 d))
  · apply Subtype.ext
    rw [Subfield.coe_mul, coe_aeval_yr_homog y c0 hc0 hg, coe_aeval_yr_homog y c0 hc0 hh, hgs]
    show _ = s * _
    ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionLatticeFinite
