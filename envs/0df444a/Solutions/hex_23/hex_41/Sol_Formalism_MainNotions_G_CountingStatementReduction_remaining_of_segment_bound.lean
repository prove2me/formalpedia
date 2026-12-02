-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.remaining_of_segment_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:27:22.528614+00:00
-- url     : https://prove2.me/submissions/2af80fd1-856c-4a21-b8ff-8f9033a4f200

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_c1.hex_de.Thm_Formalism_MainNotions_G_CountingStatementReduction_restFlat_exp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (C0 CYb Cde Ck CD Cb CE1 CE2 Cc C : ℝ) (X : flipOneThree.Inst) (hCYb : 1 ≤ CYb) (hC : 1 ≤ C)
    (h : SegmentWeightedCountingBound C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X) : ScaledSegmentRemaining C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X := by
  intro hH hY
  obtain ⟨g, ε, hε, hb, hg, hC5⟩ := h hH hY
  have hsN : X.s ≤ X.N₁ := (hH.1.2.2.2.2.1 X.j).2
  have hs : (X.s : ℝ) ≤ X.L.Y := by
    have h1 : (X.s : ℝ) ≤ (X.N₁ : ℝ) := by exact_mod_cast hsN
    have h2 : (0 : ℝ) ≤ (X.N₁ : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ ((X.S C0 CE1 CE2).t : ℝ) := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ C * (((X.S C0 CE1 CE2).t : ℝ) + 1) := by nlinarith
    have h5 : (X.N₁ : ℝ) ≤ C * (((X.S C0 CE1 CE2).t : ℝ) + 1) * X.N₁ := by nlinarith
    linarith
  exact ⟨g, ε, Real.exp 3, hε, (Real.exp_pos 3).le, hb, hg, hC5, restFlat_exp hCYb hH hs⟩
end Formalism.MainNotions.G.CountingStatementReduction
