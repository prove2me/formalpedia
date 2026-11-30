-- Prove2me | solution 1 for Formalism.L2.Pj.invC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:54:59.195909+00:00
-- url     : https://prove2.me/submissions/953da423-060c-47d4-8ac2-dfb5ae0f2dd0

import Definitions.hex_2f.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_InvProofs
import Definitions.hex_97.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatumOfRecordSignature
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (hp : ParTrC D) (hc : CxIndep D) : INVC D := by
  intro T T' h h' hcT hcT' hb j hj
  obtain ⟨U, V, dict, mu, Kf, h'', fe, Φ, pl, hiso⟩ := hp T T' h h' hcT hcT' hb j hj
  have q := hc
  unfold CxIndep at q
  have r := q T' U V dict mu Kf h' h'' j hj
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hiso
  have hm : ∀ w f, f ∈ T.C j w → Φ f ∈ T'.C j w := fun w f hf => by
    rw [(r w).1]; exact (a7 w f).1 hf
  refine ⟨fe, Φ, pl, a1, a2, a3, a4, a5, a6, ?_, a8, ?_, ?_⟩
  · intro w f; rw [(r w).1]; exact a7 w f
  · intro w σ f hf; rw [((r w).2 σ (Φ f) (hm w f hf)).1]; exact a9 w σ f hf
  · intro w σ f hf; rw [((r w).2 σ (Φ f) (hm w f hf)).2]; exact a10 w σ f hf
end Formalism.L2.Pj
