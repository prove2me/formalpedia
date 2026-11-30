-- Prove2me | solution 1 for P2M_Formalism_MainNotions_G_LatticeSystems_kappa_nonneg__aa089eac1f2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:14:26.813127+00:00
-- url     : https://prove2.me/submissions/9baee899-8340-430d-964f-07c5db15cd7c

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_99.hex_da.Thm_Formalism_MainNotions_G_LatticeSystems_kappa_nonneg
import Theorems.hex_95.hex_2a.Thm_Formalism_MainNotions_G_LatticeSystems_kp_dimV_pos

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
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {p : ℕ} (G : GAtP p) (v : Fin G.P.nV) (t Dd cStar : ℕ) (κ : ℝ)
    (h : LPprime (W := G.P.W v) (Qq := G.P.Qq v) (O := G.O) (Kf := G.Kf) p (G.P.n' v) (G.P.ι v) (G.P.σ v)
      G.P.w G.P.r (G.P.lam0 v) t Dd κ cStar) : 0 ≤ κ :=
  (kappa_nonneg G v t Dd cStar κ h).resolve_right (kp_dimV_pos G.Kf (G.P.lam0 v) (G.P.dom v)).ne'
end Formalism.MainNotions.G.LatticeSystems
