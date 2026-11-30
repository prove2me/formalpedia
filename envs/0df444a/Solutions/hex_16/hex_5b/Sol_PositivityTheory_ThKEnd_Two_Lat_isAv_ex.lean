-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.Lat.isAv_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:29:53.192146+00:00
-- url     : https://prove2.me/submissions/c753d3ef-2228-4f78-8859-14a83ee0cb93

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Theorems.hex_bd.hex_70.Thm_PositivityTheory_ThKEnd_Two_Lat_pair
import Theorems.hex_1e.hex_67.Thm_PositivityTheory_ThKEnd_Two_int_indep
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
variable {H : Type} [Group H] {ι : G →* H} {f c c' : H → ℂ}
namespace PositivityTheory.ThKEnd.Two
namespace Lat
theorem _root_.solution (L : Lat Γ) (hf : ∀ γ ∈ Γ, ∀ x, f (ι γ * x) = f x) : ∃ c, IsAv Γ ι f c := by
  have := L.cnt
  obtain ⟨μ, 𝓕, h1, h2, h3, h4⟩ := L.pair
  exact ⟨fun h => ∫ u in 𝓕, f (ι u * h) ∂μ, fun μ' 𝓕' a b d h =>
    int_indep (.mk' h2.nullMeasurableSet h3) b h4 d fun γ hγ x => by rw [map_mul, mul_assoc, hf γ hγ]⟩
end Lat
end PositivityTheory.ThKEnd.Two
