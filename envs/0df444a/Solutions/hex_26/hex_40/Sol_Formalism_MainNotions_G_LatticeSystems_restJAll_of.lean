-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.restJAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:09:02.237135+00:00
-- url     : https://prove2.me/submissions/c6f00248-e52f-402e-a1a2-48fd2f174265

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_30.hex_1d.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_kappa_nonneg__aa089eac1f2c
import Theorems.hex_dc.hex_36.Thm_Formalism_MainNotions_G_LatticeSystems_ja_restJ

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (hE : JEquiv G) (hD : G.TrivStab → G.FinClasses → JDelta G)
    (hR : Fin G.P.nV → G.FinClasses → JDelta G → JRank G)
    (hL : ∀ (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) (Dd cStar : ℕ) (κ : Fin G.P.nV → ℝ), B.Nonempty →
      JDelta G → G.TrivStab →
      (∀ v ∈ B, LPprime (W := G.P.W v) (Qq := G.P.Qq v) (O := G.O) (Kf := G.Kf) p (G.P.n' v) (G.P.ι v) (G.P.σ v)
        G.P.w G.P.r (G.P.lam0 v) (t v) Dd (κ v) cStar) → JLocal G t B Dd κ) : RestJAll G := by
  intro h1 h2 VV t Dd cStar κ _ hLP B hB hBn
  obtain ⟨v0, hv0⟩ := hBn
  exact ja_restJ G t B Dd κ v0 h2 hE (hD h1 h2)
    (hL t B Dd cStar κ ⟨v0, hv0⟩ (hD h1 h2) h1 (fun v hv => hLP v (hB hv))) (hR v0 h2 (hD h1 h2))
    (fun v hv => kappa_nonneg' G v (t v) Dd cStar (κ v) (hLP v (hB hv)))
end Formalism.MainNotions.G.LatticeSystems
