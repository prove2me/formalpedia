-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.bE_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:13:44.868+00:00
-- url     : https://prove2.me/submissions/4370f99b-e0a5-4a76-b287-8c69a433d1d5

import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
import Definitions.hex_ff.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LastNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {K : Type} [Field K] {α : Type} (b : Bool) (f : MvPolynomial α K) :
    rename (Prod.snd : Bool × α → α) (rename (fun v => (b, v)) f) = f := by
  rw [rename_rename]
  exact congrArg (fun φ => φ f) rename_id
end Formalism.MainNotions.flipOneThree.Pf
