-- Prove2me | solution 1 for GlobalTheory.LowTypeRestriction.resInj_of_determined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:21:44.247359+00:00
-- url     : https://prove2.me/submissions/b3a4fd87-2581-4023-886f-16ffda0db496

import Mathlib
import Definitions.hex_47.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityAt
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_ff.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResInjOfDetermined
import Theorems.hex_6f.hex_9f.Thm_GlobalTheory_LowTypeRestriction_lowT_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LowTypeRestriction
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LowTypeRestriction
theorem _root_.solution (h : DeterminedByLowTypes) : GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityAt.ResInj :=
  fun D _ _ _ _ _ _ _ _ _ _ R hθ i U hU hv =>
    h D _ _ (R.MW i _) R.θ hθ (lowT_ne_bot _) _ _ U hU hv
end GlobalTheory.LowTypeRestriction
