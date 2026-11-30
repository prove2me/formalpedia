-- Prove2me | solution 1 for Formalism.IndefR.Fin.Refl.continuous_jI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:31:31.869849+00:00
-- url     : https://prove2.me/submissions/6c6a376b-9ecf-4a80-a259-d7fa2eb5bb13

import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Theorems.hex_66.hex_ea.Thm_Formalism_IndefR_Fin_Refl_continuous_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  IsDedekindDomain NumberField Topology Filter Formalism.IndefR.Fin.U1
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Refl
variable {F : Type} [Field F] [NumberField F]
open Classical
namespace Formalism.IndefR.Fin.Refl
theorem _root_.solution (w : InfinitePlace F) : Continuous (jI w) := (_root_.continuous_single w).prodMk continuous_const
end Formalism.IndefR.Fin.Refl
