-- Prove2me | solution 1 for Formalism.L2.mem_goodPts_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:58.115023+00:00
-- url     : https://prove2.me/submissions/da349413-4bee-406b-941d-6a07777d1013

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedLocalCompatibility D M) {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc}
    (h : i ∈ D.nd.locs j w) (x : D.nd.X i) :
    x ∈ D.nd.Zgood i ↔ (T.ptX j w i h x).1 ∈ goodPts T j w := by
  constructor
  · intro hx
    exact ⟨i, h, x, hx, rfl⟩
  · rintro ⟨i', h', x', hx', e⟩
    have hc : T.mx j w i' = T.mx j w i := by
      rw [← (T.ptX j w i' h' x').2.1, ← (T.ptX j w i h x).2.1, e]
    have hi : i' = i := T.mx_inj j w h' h hc
    subst hi
    have : x' = x := (T.ptX j w i' h).injective (Subtype.ext e)
    rwa [← this]
end Formalism.L2
