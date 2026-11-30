-- Prove2me | solution 1 for Formalism.L2.Pj.Core.chiTriv_of_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:42:32.026934+00:00
-- url     : https://prove2.me/submissions/ce9f04ad-7b2c-4761-8c99-2372ab0996db

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Theorems.hex_4d.hex_ff.Thm_Formalism_L2_Pj_chiTriv_of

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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.Pj.Core
variable {D : D7} (T : Core D)
namespace Formalism.L2.Pj.Core
theorem _root_.solution (hunf : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → IsUnf (T.U j σ))
    (hR : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → RdInvG (T.U j σ))
    (hS : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → SecGen (T.U j σ)) :
    ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → ∀ a n, Dom a n → ∀ k, ∀ γ ∈ ((T.U j σ).X k).Γ,
      ((T.U j σ).X k).χ (laU (T.U j σ) a n k) γ = 1 :=
  fun j hj σ hσ => chiTriv_of (T.U j σ) (hunf j hj σ hσ) (hR j hj σ hσ) (hS j hj σ hσ)
end Formalism.L2.Pj.Core
