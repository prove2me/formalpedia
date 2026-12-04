-- Prove2me | solution 1 for Formalism.IndefR.PHeisFC.cont_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:58:22.021733+00:00
-- url     : https://prove2.me/submissions/128bf9ad-38e6-4ce9-83ef-a6332aaa9c30

import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis
  IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.PHeisFC
variable {D : D7}
namespace Formalism.IndefR.PHeisFC
theorem _root_.solution (V W : HSp D) (i j k) : Continuous fun x : WA V W => Phi V W x i j k := by
  unfold Phi
  exact (continuous_apply k).comp ((cE D.host.F D.host.E).continuous.comp
    ((continuous_apply j).comp (continuous_apply i)))
end Formalism.IndefR.PHeisFC
