-- Prove2me | solution 1 for GlobalTheory.LogResCurv.mInt_lower_of_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:23.592734+00:00
-- url     : https://prove2.me/submissions/6c58a13b-2937-425f-ae2e-570686e4e9e6

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshPullbackHolomorphic
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound
import Theorems.hex_fc.hex_06.Thm_GlobalTheory_LogResCurv_mInt_congr_null
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_22.hex_e1.Thm_ReciprocityTheory_AnForm_M_mIntNonneg
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open ReciprocityTheory.AnForm.P GlobalTheory.Mean4O
open scoped ENNReal
open GlobalTheory GlobalTheory.LogResCurv
noncomputable section
variable {e : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.LogResCurv
theorem _root_.solution [CompactSpace Y] [T2Space Y] (B : FinHolAtlas e Y) {Z : Set Y} {r : Y → ℝ} {Om : LocPot Y}
    (hB : IsBd B Z r Om) {K C : ℝ} (hK : 0 ≤ K) (hT : Tail B Z r Om K C) (Φ : Fin e → LocPot Y)
    (hΦ : ∀ i, IsPotential B (Φ i)) (hp : ∀ i, IsPsh B (Φ i)) (hl : ∀ i, ListForm B Z r Om K (Φ i))
    {g : Y → ℝ} (hg : Continuous g) (hb : ∀ x, x ∉ Z → -(K * Real.log (r x)) ≤ g x) :
    -(K * (C * Real.log (Real.exp 1) ^ (e + 1) / Real.exp 1)) ≤ mInt B Φ g := by
  obtain ⟨hint, -, htail⟩ := hT Φ hl
  have h1 := htail (Real.exp 1) le_rfl
  have hcut : (GlobalTheory.Mean4O.cut Z {x | Real.exp 1 ≤ r x} fun x => Real.log (r x)) = GlobalTheory.Mean4O.cut Z Set.univ fun x => Real.log (r x) := by
    unfold GlobalTheory.Mean4O.cut
    congr 1
    ext x
    exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨hB.2.2.2.2.2.1 x h.2, h.2⟩⟩
  rw [hcut] at h1
  have hlin := mIntLinear B Φ hΦ K _ g hint (mIntegrableCont B Φ hΦ g hg)
  have hnn := mIntNonneg B Φ hΦ hp (fun x => max (K * GlobalTheory.Mean4O.cut Z Set.univ (fun x => Real.log (r x)) x + g x) 0)
    fun _ => le_max_right _ _
  rw [← mInt_congr_null B Φ Z hB.2.1 (fun x => K * GlobalTheory.Mean4O.cut Z Set.univ (fun x => Real.log (r x)) x + g x) _
    (fun x hx => (max_eq_left (by
      rw [GlobalTheory.Mean4O.cut, Set.indicator_of_mem (show x ∈ Set.univ ∩ Zᶜ from ⟨trivial, hx⟩)]
      linarith [hb x hx])).symm), hlin] at hnn
  have := mul_le_mul_of_nonneg_left h1 hK
  linarith
end GlobalTheory.LogResCurv
