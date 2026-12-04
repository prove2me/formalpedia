-- Prove2me | solution 1 for Formalism.IndefR.Eqv.ellIndep_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:12.746271+00:00
-- url     : https://prove2.me/submissions/6b231553-3475-44de-b733-73ffcea569c8

import Definitions.hex_0f.hex_b1.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedTheta
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
import Theorems.hex_91.hex_f9.Thm_Formalism_IndefR_Eqv_countable_ratMx
import Theorems.hex_03.hex_c3.Thm_Formalism_IndefR_Eqv_f_embI_periodic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution : EllIndep D := by
  intro ψ _ S T r C hC μ 𝓕 𝓕' hμ h𝓕 h𝓕' f hf
  haveI := hμ
  haveI : Countable (ratMx D r S.rank) := countable_ratMx r S.rank
  unfold ellI
  exact h𝓕.setIntegral_eq h𝓕' (fun γ a => f_embI_periodic ψ S T hC hf γ a)
end Formalism.IndefR.Eqv
