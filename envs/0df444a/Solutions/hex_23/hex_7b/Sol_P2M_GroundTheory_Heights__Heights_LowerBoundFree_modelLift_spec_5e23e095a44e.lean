-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_modelLift_spec_5e23e095a44e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:49:50.836084+00:00
-- url     : https://prove2.me/submissions/c19c4e0b-2551-41d9-a7f4-051471fc5a8d

import Mathlib
import Definitions.hex_2f.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelPtsIntegrable
import Definitions.hex_b9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ModelProjObjects

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution (M : CxModel P e) (x : M.Xc) :
    (∀ y ∈ modelU M x, modelLift M x y ∈ mcPts P ∧ M.proj (modelLift M x y) = y) ∧
      ∀ p, M.atlas.HoloOn (modelU M x) fun y => modelLift M x y p :=
  (M.sections x).choose_spec.2.2.choose_spec
end GroundTheory.Heights₂.Heights.LowerBoundFree
