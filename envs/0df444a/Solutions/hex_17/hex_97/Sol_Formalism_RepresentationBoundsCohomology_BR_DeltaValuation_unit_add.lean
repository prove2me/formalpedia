-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.DeltaValuation.unit_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:23:17.841794+00:00
-- url     : https://prove2.me/submissions/397a0646-88a6-4df4-85a5-a1b5aff78e4c

import Definitions.hex_5f.hex_5c.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_WachTwistTheoremDeltaClause
import Definitions.hex_5f.hex_33.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveTopHolds
import Definitions.hex_37.hex_05.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SelmerInjColumnPlace
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG IsDiscreteValuationRing
open Formalism.RepresentationBoundsCohomology.BR.DeltaValuation
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.RepresentationBoundsCohomology.BR.DeltaValuation
theorem _root_.solution {w a : O} (hw : IsUnit w) (ha : ¬ IsUnit a) : IsUnit (w + a) := by
  by_contra h
  have h1 : w + a ∈ nonunits O := h
  have h2 : -a ∈ nonunits O := by
    intro hh
    exact ha (by simpa using hh.neg)
  have h3 := IsLocalRing.nonunits_add h1 h2
  rw [add_neg_cancel_right] at h3
  exact h3 hw
end Formalism.RepresentationBoundsCohomology.BR.DeltaValuation
