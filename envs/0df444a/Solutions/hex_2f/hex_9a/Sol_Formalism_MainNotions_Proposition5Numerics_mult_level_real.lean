-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.mult_level_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T11:18:23.783551+00:00
-- url     : https://prove2.me/submissions/087cbbf1-40c0-4443-98ad-580bc652b6b6

import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_e8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TriangularCountLeSq
import Theorems.hex_1e.hex_60.Thm_Formalism_MainNotions_Proposition5Numerics_natlog_le_three
import Theorems.hex_77.hex_45.Thm_Formalism_MainNotions_Proposition5Numerics_two_a_le_cube
import Theorems.hex_ef.hex_72.Thm_Formalism_MainNotions_Proposition5Numerics_mult_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] {ι : Type} [Fintype ι] {n : ℕ} (d : ι → ℕ) (be : ι × Fin n →₀ ℕ)
    (hbe : ∀ x, multideg be x = d x) (N : ℕ) (a : ℝ) (ha : 2 ≤ a) (hcard : Fintype.card ι ≤ N)
    (hd : ∀ x, (d x : ℝ) ≤ 2 * a) :
    (padicValNat p (∏ x, (d x).factorial) : ℝ) - (padicValNat p (expFact be) : ℝ) ≤
      (N : ℝ) * ((n : ℝ) * (3 * Real.logb p a)) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hℓ : 0 ≤ Real.logb p a := Real.logb_nonneg hp1 (by linarith)
  have h := mult_level p d be hbe
  have h' : (padicValNat p (∏ x, (d x).factorial) : ℝ) ≤
      (padicValNat p (expFact be) : ℝ) + ((∑ x, n * Nat.log p (d x) : ℕ) : ℝ) := by exact_mod_cast h
  have hs : ((∑ x, n * Nat.log p (d x) : ℕ) : ℝ) ≤ (N : ℝ) * ((n : ℝ) * (3 * Real.logb p a)) := by
    push_cast
    calc ∑ x, (n : ℝ) * ((Nat.log p (d x) : ℕ) : ℝ) ≤ ∑ _x : ι, (n : ℝ) * (3 * Real.logb p a) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact natlog_le_three p _ a hp2 (by linarith) (le_trans (hd x) (two_a_le_cube a ha))
      _ = (Fintype.card ι : ℝ) * ((n : ℝ) * (3 * Real.logb p a)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((n : ℝ) * (3 * Real.logb p a)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  linarith
end Formalism.MainNotions.Proposition5Numerics
