-- Prove2me | solution 1 for Formalism.L2.Pj.mass_eq_of_isVolPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:32:27.322683+00:00
-- url     : https://prove2.me/submissions/d2ae4381-3a78-4ae5-9008-9865a7219923

import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.L2 Formalism.L2.Pj
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (h : VolTieG D) (V : HSp D) (hs : V.SigOK) {μ : Measure (GA D V)}
    {𝓕 : Set (GA D V)} (hp : IsVolPair D V μ 𝓕) : μ 𝓕 = ENNReal.ofReal (D.vol V) := by
  obtain ⟨hμ, h𝓕⟩ := hp
  exact ((h V hs).2 μ hμ).2 𝓕 h𝓕
end Formalism.L2.Pj
