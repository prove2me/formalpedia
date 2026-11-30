-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.PT.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:54:25.861838+00:00
-- url     : https://prove2.me/submissions/f62ca240-f007-4669-b10b-c36649346c38

import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Finset Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.TL
namespace PT
theorem _root_.solution {d : ℕ} {f g : ℂ → A} {c c' : A} (h : PT d f c) (e : ∀ s, f s = g s) (e' : c = c') : PT d g c' := by
  have hfg : f = g := funext e
  subst hfg
  subst e'
  exact h
end PT
end Formalism.FourierDecayAlt.TL
