-- Prove2me | solution 1 for GlobalTheory.T.noInvDual_of_setup_of_isDual_of_tame_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:00:11.518476+00:00
-- url     : https://prove2.me/submissions/75ee3e86-dad4-4e0b-bbca-ac7cde37e06b

import Mathlib
import Definitions.hex_6e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvDualOfSetup
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_7e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvDualOfSetupStatement
import Theorems.hex_c8.hex_89.Thm_GlobalTheory_NewPrime_noInvDual_of_setup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X) (i : X.Tw) (s : X.Sig i), ∀ (A : Type) [CommRing A] [IsLocalRing A] [Finite A] [Algebra (X.O0 i) A] (κ : GE N →* Aˣ) (Q : Finset (PlE D.host)) (ρ : GE N →* GL (Fin D.R.r) (X.O0 i)) (z : GE N), Setup bkP i s κ Q → IsDual i s ρ → IsTameInertiaElementAtTwistPrime X i z → NoInvDual i κ ρ := by
  first | exact @GlobalTheory.NewPrime.noInvDual_of_setup | exact GlobalTheory.NewPrime.noInvDual_of_setup | (intros; apply GlobalTheory.NewPrime.noInvDual_of_setup <;> assumption)
end _root_.GlobalTheory.T
