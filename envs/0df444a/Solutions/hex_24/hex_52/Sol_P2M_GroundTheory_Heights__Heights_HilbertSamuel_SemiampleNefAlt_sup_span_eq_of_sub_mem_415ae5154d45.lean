-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_sup_span_eq_of_sub_mem_415ae5154d45
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:37:10.659453+00:00
-- url     : https://prove2.me/submissions/6b010d1d-82cd-4795-b5eb-569c201cd02d

import Mathlib
import Definitions.hex_44.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSemiampleNef
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d5.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiampleNef
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab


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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
theorem _root_.solution {W : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)} {x y : ReciprocityTheory.ChartRestriction.G.Geo.MRing ι}
    (h : x - y ∈ W) : W ⊔ Ideal.span {x} = W ⊔ Ideal.span {y} := by
  have key : ∀ x y : ReciprocityTheory.ChartRestriction.G.Geo.MRing ι, x - y ∈ W → W ⊔ Ideal.span {x} ≤ W ⊔ Ideal.span {y} := by
    intro x y hxy
    refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    have : x = (x - y) + y := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hxy) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self y))
  refine le_antisymm (key x y h) (key y x ?_)
  have : y - x = -(x - y) := by ring
  rw [this]
  exact W.neg_mem h
end GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
