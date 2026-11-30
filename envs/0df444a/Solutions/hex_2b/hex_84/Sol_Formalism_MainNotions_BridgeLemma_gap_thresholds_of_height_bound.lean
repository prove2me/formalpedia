-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.gap_thresholds_of_height_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:03:25.892779+00:00
-- url     : https://prove2.me/submissions/8cb41a9d-5b53-455f-be45-7ffed8af7e95

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_e5.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_one_le_discriminant_root
import Theorems.hex_97.hex_c0.Thm_Formalism_MainNotions_BridgeLemma_one_le_autInst_f
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {Cb Ch : ℝ}
    (hH : ∀ (n q f : ℕ) (b rd h : ℝ), 1 ≤ n → 1 ≤ f → q ^ 2 ≤ n → 2 ≤ b → 1 ≤ rd →
      Ch * (n : ℝ) ^ 19 * (f : ℝ) ^ 5 * Real.log (b * rd) ≤ h →
      120 * (n : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 2) ≤ h ∧ Cb * (n : ℝ) ^ 2 * Real.sqrt q ≤ h ∧ 32 * (n : ℝ) * q < h)
    (X : CData) {n₀ : ℕ} {A C cb : ℝ} (h1 : 1 ≤ n₀) (hC : Ch ≤ C) (hX : X.HypC n₀ A C cb) :
    X.GapAboveThreeHalvesPower ∧ X.GapAboveSquareRootThreshold Cb := by
  obtain ⟨⟨⟨hn, ⟨p, q, hpq, hq⟩, hb, -⟩, -, -⟩, hh, -, -⟩ := hX
  have hrd := one_le_discriminant_root X.I
  have hlog : 0 ≤ Real.log (X.b * X.I.rd) := Real.log_nonneg (by nlinarith)
  have hle : Ch * (X.I.n : ℝ) ^ 19 * (X.I.f : ℝ) ^ 5 * Real.log (X.b * X.I.rd) ≤ X.h := by
    refine le_trans ?_ hh
    have : 0 ≤ (X.I.n : ℝ) ^ 19 * (X.I.f : ℝ) ^ 5 * Real.log (X.b * X.I.rd) := by positivity
    nlinarith
  have key : ∀ v, 120 * (X.I.n : ℝ) * (q0At X.I v : ℝ) ^ ((3 : ℝ) / 2) ≤ X.h ∧
      Cb * (X.I.n : ℝ) ^ 2 * Real.sqrt (q0At X.I v : ℝ) ≤ X.h := by
    intro v
    have hq0 : q0At X.I v ≤ q := by
      unfold q0At
      rw [(hpq v).2]
      exact min_le_right _ _
    have := hH X.I.n (q0At X.I v) X.I.f X.b X.I.rd X.h (le_trans h1 hn) (one_le_autInst_f X.I)
      (le_trans (Nat.pow_le_pow_left hq0 2) hq) hb hrd hle
    exact ⟨this.1, this.2.1⟩
  exact ⟨fun v => (key v).1, fun v => (key v).2⟩
end Formalism.MainNotions.BridgeLemma
