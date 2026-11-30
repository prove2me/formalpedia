-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_PY_line_5472eafa9f30
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:26:37.547509+00:00
-- url     : https://prove2.me/submissions/b721e221-9634-4016-a27e-37561cdb62f8

import Mathlib
import Definitions.hex_17.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_HasCoverByOne
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
import Theorems.hex_7f.hex_63.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_rhoY_injective_f6762721f805
import Theorems.hex_2b.hex_07.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_thetaY_coneY_bcb85f3783ed
import Theorems.hex_35.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_coneY_spec_113a3ee42542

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.Line
theorem _root_.solution : (linePl II hII).PY = ⊥ := by
  ext f
  simp only [Ideal.mem_bot]
  constructor
  · intro hf
    have h1 : mConeMap (linePl II hII).yY f = 0 := hf
    have hinj : Function.Injective
        (fun g : MvPolynomial (Unit ⊕ (Unit × Fin ((lineData II hII).N - 1))) (MvPolynomial (GIdx II hII) Ω) =>
          MvPolynomial.map (algebraMap (MvPolynomial (GIdx II hII) Ω) (linePl II hII).ΩY) g) :=
      MvPolynomial.map_injective _ (IsFractionRing.injective _ _)
    have h2 : coneY II hII f = 0 := by
      apply hinj
      simp only [map_zero]
      exact (coneY_spec II hII f).trans h1
    apply rhoY_injective II hII
    rw [← thetaY_coneY, h2, map_zero, map_zero]
  · rintro rfl
    exact zero_mem _
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line
