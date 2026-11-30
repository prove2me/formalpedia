-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.je_H_Le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:52:12.549334+00:00
-- url     : https://prove2.me/submissions/ef9ed714-36ff-4969-83a3-ec52aca2742a

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_la_indep
import Theorems.hex_ab.hex_0f.Thm_Formalism_MainNotions_G_LatticeSystems_lb_inj
import Theorems.hex_dc.hex_4c.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_je_Hten__6d30f1979226
import Theorems.hex_ec.hex_6d.Thm_Formalism_MainNotions_G_LatticeSystems_je_g_det
import Theorems.hex_af.hex_73.Thm_Formalism_MainNotions_G_LatticeSystems_je_LeAt
import Theorems.hex_b8.hex_bd.Thm_Formalism_MainNotions_G_LatticeSystems_je_LeAt_lat
import Theorems.hex_5c.hex_e1.Thm_Formalism_MainNotions_G_LatticeSystems_je_dom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (S T : Lat G v)
    (he : IsEdge p (G.P.n' v) G.P.r (⟨S, T⟩ : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1))) (z : Pol G v)
    (hz : z ∈ Hten G.O (G.P.lam0 v) fun s => LeAt p (G.P.ι v) (G.P.σ v) G.P.w s.val
      (⟨S, T⟩ : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1))) :
    je_loc G v A z ∈ Hten G.O (G.P.lam0 v) fun s => LeAt p (G.P.ι v) (G.P.σ v) G.P.w s.val
      (⟨S.map (nt_phi (G.P.W v) A), T.map (nt_phi (G.P.W v) A)⟩ : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) :=
  je_Hten' (la_indep (lb_inj G v)) (G.P.lam0 v) (je_dom G v) (je_g G v A) (je_g_det G v A) _ _
    (fun s => je_LeAt_lat G v s.val _ he) (fun s => je_LeAt G v A s S T) z hz
end Formalism.MainNotions.G.LatticeSystems
