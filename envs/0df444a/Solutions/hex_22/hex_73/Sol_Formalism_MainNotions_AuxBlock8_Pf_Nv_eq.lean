-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.Nv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:09:39.897242+00:00
-- url     : https://prove2.me/submissions/d75fc4a5-de13-4c28-9901-887418efa317

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Theorems.hex_59.hex_89.Thm_Formalism_MainNotions_AuxBlock8_Pf_phi_inj
import Theorems.hex_f6.hex_43.Thm_Formalism_MainNotions_AuxBlock8_Pf_topsOn_eq_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (X : Inst D L) (p : ℕ) (hc : IsResidueClassZero D p) (t0 : HH D) (ht0 : t0 ∈ reps X p) :
    Nv X p t0 = (topsPos D p t0).card := by
  unfold Nv
  rw [topsOn_eq_image X p hc t0 ht0, Finset.card_image_of_injective _ (phi_inj p t0)]
end Formalism.MainNotions.AuxBlock8.Pf
