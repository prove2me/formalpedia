-- Prove2me | solution 1 for Formalism.L2.Theta.ThetaTiedDef.isoDefIffTypeAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:05:50.48952+00:00
-- url     : https://prove2.me/submissions/2a2f24af-69dd-4bf4-893e-7acae203b5fe

import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Theorems.hex_82.hex_26.Thm_Formalism_L2_Theta_sParGap_of_isDefinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : ThetaX D}
namespace Formalism.L2.Theta
namespace ThetaTiedDef
theorem _root_.solution {T : ThetaTied D X} (h : ThetaTiedDef T) (ty : TypTied T) : IsoDefIffTypeAt T := by
  intro θ hθ V hs hd P hP F
  rw [← h.typ V hs hd P hP]
  exact ty.2 θ hθ V hs P hP (sParGap_of_isDefinite hd P) F
end ThetaTiedDef
end Formalism.L2.Theta
