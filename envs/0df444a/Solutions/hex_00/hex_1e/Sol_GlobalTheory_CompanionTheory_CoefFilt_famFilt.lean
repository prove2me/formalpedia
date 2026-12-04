-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefFilt.famFilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:36:24.518942+00:00
-- url     : https://prove2.me/submissions/55d3746d-c011-449e-af07-fff3e199509d

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_35.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentOdeFirstStatement
import Definitions.hex_c3.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentOdeSecondStatement
import Definitions.hex_6e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapStarMul
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_d3.hex_4f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FamilyFiltration
import Theorems.hex_5d.hex_75.Thm_GlobalTheory_CompanionTheory_CoefFilt_wInt_anti
import Theorems.hex_42.hex_3a.Thm_GlobalTheory_CompanionTheory_CoefFilt_shift_mem
import Theorems.hex_73.hex_96.Thm_GlobalTheory_CompanionTheory_CoefFilt_eig_bounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefFilt
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefFilt
theorem _root_.solution : CompanionTheory.RgExh.Dec.J.FamFilt := by
  intro n ε X ι c A μ hc hA _ hs
  obtain ⟨s0, h0⟩ := hs
  have hG : Formalism.REAL.inG ε A := hA.1
  refine ⟨⟨Nsub hc hG μ, ?_, ?_, ?_, ?_⟩, fun s u => Iff.rfl⟩
  · intro s s' hss u hu i
    filter_upwards [hu i] with x h
    exact lt_of_le_of_lt (wInt_anti hss _) h
  · exact ⟨s0, eq_top_iff.2 fun u _ => h0 u⟩
  · intro Y k hY s u hu
    exact shift_mem hc hG μ Y k hY s u hu
  · intro s s' hlt htop z u hu hv
    exact eig_bounds hc hG μ hlt (fun v => by
      have : v ∈ Nsub hc hG μ s := by rw [htop]; trivial
      exact this) z u hu hv
end GlobalTheory.CompanionTheory.CoefFilt
