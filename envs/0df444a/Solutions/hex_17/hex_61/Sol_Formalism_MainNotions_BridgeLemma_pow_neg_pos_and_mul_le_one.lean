-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.pow_neg_pos_and_mul_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:41:20.463465+00:00
-- url     : https://prove2.me/submissions/ca112379-e2bd-49c0-b704-d7b2ddb161c1

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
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
open Formalism.HermitianLatticeCounting.S7 (Ydat epsN)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {n q : ℕ} {Y C₁ : ℝ} (hq : 1 ≤ q) (hC₁ : 1 ≤ C₁) (hn : 1 ≤ n) (hY : 2 * (n : ℝ) ≤ Y) :
    0 < Y ^ (-(C₁ * q)) ∧ (n : ℝ) * Y ^ (-(C₁ * q)) ≤ 1 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hYpos : 0 < Y := by linarith
  refine ⟨Real.rpow_pos_of_pos hYpos _, ?_⟩
  have h0 : (1 : ℝ) ≤ C₁ * q := by nlinarith
  have h1 : Y ^ (-(C₁ * q)) ≤ Y ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.rpow_neg_one] at h1
  calc (n : ℝ) * Y ^ (-(C₁ * q)) ≤ (n : ℝ) * Y⁻¹ := by gcongr
    _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hYpos]
        linarith
end Formalism.MainNotions.BridgeLemma
