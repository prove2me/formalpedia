-- Prove2me | solution 1 for GlobalTheory.T.isComplementedSubrep_localMatrixRep_twistedSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:04:32.448153+00:00
-- url     : https://prove2.me/submissions/63e65399-ed63-4357-81a6-1fe539b0f2da

import Mathlib
import Definitions.hex_04.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsComplementedSubrepLocalMatrixRepTwistedSum
import Mathlib
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsComplementedSubrepLocalMatrixRepTwistedSumStatement
import Theorems.hex_7a.hex_35.Thm_GlobalTheory_Pass_LocDual_isSummandTw_locU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), GoodR D.nd i r →
    ∀ (Xs : Set (D.nd.X i)) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (k : ℕ) (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (hSub : SubTw i r Xs M),
      IsSummandTw i w hw r Xs (locU i w hw M hSub.1) := by
  first | exact @GlobalTheory.Pass.LocDual.isSummandTw_locU | exact GlobalTheory.Pass.LocDual.isSummandTw_locU | (intros; apply GlobalTheory.Pass.LocDual.isSummandTw_locU <;> assumption)
end _root_.GlobalTheory.T
