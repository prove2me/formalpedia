-- Prove2me | solution 1 for Formalism.ExponentWindows.G.partners_model_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:53:59.193334+00:00
-- url     : https://prove2.me/submissions/e3c4bdd8-c445-40df-baa8-513e52902e5f

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_91.hex_02.Thm_Formalism_ExponentWindows_E_partners_primitive_holds
import Theorems.hex_79.hex_08.Thm_Formalism_ExponentWindows_G_third_partner_orders
import Theorems.hex_b9.hex_26.Thm_Formalism_ExponentWindows_G_third_partner_estimate
import Theorems.hex_a1.hex_42.Thm_Formalism_ExponentWindows_G_filtration_regular_holds
import Theorems.hex_b1.hex_0a.Thm_Formalism_ExponentWindows_G_filtration_shape_holds
import Theorems.hex_37.hex_00.Thm_Formalism_ExponentWindows_G_filtration_isomorphism_holds
import Theorems.hex_11.hex_dc.Thm_Formalism_ExponentWindows_G_units_at_level_holds
import Theorems.hex_2d.hex_6d.Thm_Formalism_ExponentWindows_G_filtration_saturation_holds
import Theorems.hex_49.hex_c6.Thm_Formalism_ExponentWindows_G_filtration_partner_holds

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
theorem _root_.solution : PartnersModel := by
  intro O _ _ _ ϖ B n _ V _ _ L c ell hh H r S LL _ _ Ks _ _ Δ D _ _ R j M g G Sz h sig e lam
    hϖ hdvd hp h3 hE3 hE4 hj1 hj hsig hP
  have hFl := filtration_isomorphism_holds O B n V L c ell _ r S LL Ks Δ D R j M g H rfl
    (filtration_shape_holds O B ell j M g hj hE3) hP.k1b hP.unitsAt hP.flDef
  have hM : 3 * g ≤ (B.ℓ - 1) * M := by
    obtain ⟨h1, -, -, -, h5, -⟩ := hP.num
    omega
  have hod : ∀ s < ell, (0 : ℤ) ≤ (ordF ell j B.ℓ M g s : ℤ) - (H s : ℤ) := by
    intro s hs
    have h1 := third_partner_orders ell j B.ℓ M g G Sz R.η h R.kind R.b hP.num s hs
    rw [hP.H_eq s hs]
    cases hk : R.kind s <;> simp only [hk] at h1 ⊢ <;> omega
  obtain ⟨a1, a2, a3, a4⟩ := E.partners_primitive_holds O ϖ B n V L c ell hh H r S j M g sig e hϖ hdvd hp
    h3 hE3 hE4 hj1 hj hM hsig
    { invX := hP.invX, invP := hP.invP, p9 := hP.p9, p5h := hP.p5h, hh_le := hP.hh_le,
      span := hP.span, mem := hP.mem, pa1b := hP.pa1b,
      unitsAt := units_at_level_holds O B n V L c ell _ r S LL Ks Δ D R hP.unitsAt
        (fun s hs => (hP.filt s hs).1.1),
      flP := filtration_partner_holds O B n V L c ell _ r S LL Ks Δ D R _ hP.flDef hP.locReg,
      flSat := filtration_saturation_holds O B n V L c ell _ r S LL Ks Δ D R _ hP.ell_ne hFl }
  exact ⟨a1, a2, a3, a4,
    third_partner_estimate O B n V L c ell _ r S LL Ks Δ D R j M g G Sz h H hP.num hP.H_eq hP.filt hFl,
    filtration_regular_holds O B n V L c ell _ r S LL Ks Δ D R ϖ H _ lam rfl hP.k1b hFl hod hP.locLIs
      hP.lamInd hP.compl⟩
end Formalism.ExponentWindows.G
