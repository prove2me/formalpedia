-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_mem_chartRingZ_yr_70cc2e7497f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:40:41.045143+00:00
-- url     : https://prove2.me/submissions/3995c699-afc8-4584-8486-c74761e31d3d

import Mathlib
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Theorems.hex_30.hex_89.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_map_chartRingZ_yr_becdc2c8c417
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
omit [Fintype K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionLatticeFinite
theorem _root_.solution (c : ∀ k, ι k) {x : fnField y} (hx : (x : Ω) ∈ chartRingZ y c) :
    x ∈ chartRingZ (yr y c0 hc0) c := by
  rw [← map_chartRingZ_yr y c0 hc0 c] at hx
  obtain ⟨x', hx', he⟩ := Subalgebra.mem_map.mp hx
  have : x' = x := Subtype.ext he
  rwa [← this]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionLatticeFinite
