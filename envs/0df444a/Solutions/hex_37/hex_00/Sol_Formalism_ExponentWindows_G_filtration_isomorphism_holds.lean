-- Prove2me | solution 1 for Formalism.ExponentWindows.G.filtration_isomorphism_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:42:27.955711+00:00
-- url     : https://prove2.me/submissions/7fb39d36-9bbd-4a80-b450-ef63fd5dbd83

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_65.hex_44.Thm_Formalism_ExponentWindows_G_PT_fl_iff
import Theorems.hex_40.hex_08.Thm_Formalism_ExponentWindows_G_PT_rho_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open PT
namespace Formalism.ExponentWindows.G
theorem _root_.solution : FlIsOf := by
  intro O _ B n V _ _ L c ell Λ r S LL _ _ Ks _ _ Δ D _ _ R j M g H hΛ hf hb hu hFl s hs e
  obtain ⟨u, hfu⟩ := hf
  obtain ⟨ε₁, h1⟩ := rho_prod R hb hu s hs H
  obtain ⟨ε₂, h2⟩ := rho_prod R hb hu s hs (ordF ell j B.ℓ M g)
  have h1' : R.ρ s Λ = (ε₁ : PowerSeries (Ks s)) * PowerSeries.X ^ H s :=
    (congrArg (R.ρ s) hΛ).trans h1
  have hX := ((hu s hs).1).pow M
  have h3 : R.ρ s (B.ff' ell j M g) =
      ((Units.map (R.ρ s : PowerSeries O →* PowerSeries (Ks s)) u * hX.unit * ε₂ :
        (PowerSeries (Ks s))ˣ) : PowerSeries (Ks s)) * PowerSeries.X ^ ordF ell j B.ℓ M g s := by
    rw [hfu, map_mul, map_mul, map_pow, h2]
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec]
    ring
  rw [hFl s hs e, R.pr_smul, h1', h3]
  exact fl_iff _ _ _ _ _
end Formalism.ExponentWindows.G
