-- Prove2me | solution 1 for Formalism.MainNotions.Pk.EvL.and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:43:02.211093+00:00
-- url     : https://prove2.me/submissions/340597c9-208f-45a8-a19e-92359ae2b063

import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_e4.hex_bd.Def_Formalism_SharpRestriction_SmoothDesignExistence_EvSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions
namespace Formalism.MainNotions.Pk
namespace EvL
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} {P Q : ∀ x, Fm.x1 < x → Fm.Ix x → Prop} (hP : EvL Fm P) (hQ : EvL Fm Q) :
    EvL Fm fun x hx i => P x hx i ∧ Q x hx i := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  exact ⟨max a b, fun x hx h1 i =>
    ⟨ha x (le_trans (le_max_left _ _) hx) h1 i, hb x (le_trans (le_max_right _ _) hx) h1 i⟩⟩
end EvL
end Formalism.MainNotions.Pk
