-- Prove2me | solution 1 for GlobalTheory.MatHaar.eq_smul_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:12.462587+00:00
-- url     : https://prove2.me/submissions/572ff050-13f4-46ac-9a74-89c55ac627f9

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Theorems.hex_3b.hex_05.Thm_GlobalTheory_MatHaar_map_pull
import Theorems.hex_f8.hex_5f.Thm_GlobalTheory_MatHaar_pull_left
import Theorems.hex_c9.hex_f8.Thm_GlobalTheory_MatHaar_pull_sigmaFinite
import Theorems.hex_65.hex_04.Thm_GlobalTheory_MatHaar_factor_pos_lt_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MatHaar
open PI Topology
variable {m : ℕ}
variable {G : Set (Mx m)} {hG : IsMatGroup G}
namespace GlobalTheory.MatHaar
theorem _root_.solution (hG : IsMatGroup G) (μ : Measure (MtM m)) (hμ : IsHaarOnM G μ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ μ = c • (haar0 hG).map inc := by
  obtain ⟨h1, h2, h3, h4⟩ := hμ
  have := pull_sigmaFinite (hG := hG) μ
  have := pull_left (hG := hG) μ h4
  have e := Measure.haarMeasure_unique (pull hG μ) (Classical.arbitrary _)
  have e' : μ = (pull hG μ (Classical.arbitrary (TopologicalSpace.PositiveCompacts (Grp G hG)) :
      TopologicalSpace.PositiveCompacts (Grp G hG))) • (haar0 hG).map inc := by
    rw [← Measure.map_smul]
    refine (map_pull (hG := hG) μ h3).symm.trans ?_
    exact congrArg (Measure.map inc) e
  obtain ⟨a, b⟩ := factor_pos_lt_top μ _ h2 _ e'
  exact ⟨_, a, b, e'⟩
end GlobalTheory.MatHaar
