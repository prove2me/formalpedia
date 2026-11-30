-- Prove2me | solution 1 for P2M_Formalism_MainNotions_G_LatticeSystems_lb_Hdual_le_Re__bd5b1cbc140e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:06:06.519482+00:00
-- url     : https://prove2.me/submissions/ce330186-bc44-48eb-a753-41fd2eec988a

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_8d.hex_69.Thm_Formalism_MainNotions_G_LatticeSystems_ch_w_ne_zero
import Theorems.hex_e6.hex_f3.Thm_Formalism_MainNotions_G_LatticeSystems_lb_steps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (hE : RestEdgeLat G v)
    (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) (he : IsEdge p (G.P.n' v) G.P.r e) :
    dualLat G.O G.Kf (HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) e.tgt) ≤
      Re' p (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) e := by
  intro φ hφ
  have hw := ch_w_ne_zero G v
  refine ⟨(algebraMap G.O G.Kf G.P.w ^ Ar G.P.r (G.P.lam0 v)) • φ, ?_, ?_⟩
  · intro z hz
    have h1 := hφ ((algebraMap G.O G.Kf G.P.w ^ Ar G.P.r (G.P.lam0 v)) • z) ((lb_steps G v hE e he).2 _ hz)
    rw [map_smul] at h1
    exact h1
  · show (algebraMap G.O G.Kf G.P.w ^ (-Ar G.P.r (G.P.lam0 v))) •
      (algebraMap G.O G.Kf G.P.w ^ Ar G.P.r (G.P.lam0 v)) • φ = φ
    rw [smul_smul, ← zpow_add₀ hw, neg_add_cancel, zpow_zero, one_smul]
end Formalism.MainNotions.G.LatticeSystems
