-- Prove2me | solution 1 for Formalism.IndefR.Fin.Refl.mul_jI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:18:34.039752+00:00
-- url     : https://prove2.me/submissions/2e2abe38-d238-45f5-a196-a797c2539db8

import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Theorems.hex_43.hex_17.Thm_Formalism_IndefR_Fin_Refl_af_ext
import Theorems.hex_3d.hex_3f.Thm_Formalism_IndefR_Fin_Refl_jI_snd
import Theorems.hex_d0.hex_7e.Thm_Formalism_IndefR_Fin_Refl_jI_self
import Theorems.hex_44.hex_e0.Thm_Formalism_IndefR_Fin_Refl_jI_ne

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
namespace Formalism.IndefR.Fin.Refl
theorem _root_.solution (w : InfinitePlace F) (a : AF F) (y : w.Completion) : a * jI w y = jI w (piI w a * y) := by
  refine af_ext (fun w' => ?_) (fun v => ?_)
  · show a.1 w' * (jI w y).1 w' = (jI w (piI w a * y)).1 w'
    by_cases h : w' = w
    · subst h
      rw [jI_self, jI_self]
      rfl
    · rw [jI_ne _ h, jI_ne _ h, mul_zero]
  · show a.2 v * (jI w y).2 v = (jI w (piI w a * y)).2 v
    rw [jI_snd, jI_snd, mul_zero]
end Formalism.IndefR.Fin.Refl
