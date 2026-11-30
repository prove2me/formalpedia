-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_segreJoin_e83f0d1a05f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:20.561195+00:00
-- url     : https://prove2.me/submissions/589215a6-aeff-4c38-bfd1-274d3e270807

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Theorems.hex_04.hex_52.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreChart_eta_fad50a9f266b
import Theorems.hex_e8.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreVec_ne_zero_238326348728
import Theorems.hex_7f.hex_53.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreChart_adm_0ab180ca58f9
import Theorems.hex_a8.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_segreChart_afcad7f65274
import Theorems.hex_8c.hex_75.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_le_segre_a7e2bbf223bb
import Theorems.hex_f0.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segre_diag_le_651d04624726

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (β : K → ℤ) (n : ℕ) (η : Fin n → Ω) :
    GeneratesOver S (segreJoin y) (pullDeg β) η ↔ GeneratesOver S y β η := by
  constructor
  · intro h c hc
    obtain ⟨u, hu, hsum⟩ := h (segreChart c c) (segreChart_adm y (segreVec_ne_zero y hc) hc)
    rw [prod_segreChart] at hsum
    exact ⟨u, fun j => segre_diag_le y c (hu j), hsum⟩
  · intro h C hC
    obtain ⟨d, c, rfl⟩ := segreChart_eta C
    obtain ⟨u, hu, hsum⟩ := h c fun k => hC (Sum.inr k)
    exact ⟨u, fun j => chartRingOver_le_segre y d c (hu j), by rw [prod_segreChart]; exact hsum⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
