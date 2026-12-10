-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.DnoOf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T11:18:20.909017+00:00
-- url     : https://prove2.me/submissions/3854f94c-4786-44a4-8170-dcf7b3b03b0a

import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_e8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TriangularCountLeSq
import Theorems.hex_1e.hex_60.Thm_Formalism_MainNotions_Proposition5Numerics_natlog_le_three
import Theorems.hex_a1.hex_10.Thm_Formalism_MainNotions_Proposition5Numerics_sq_add_le_cube
import Theorems.hex_1c.hex_a5.Thm_Formalism_MainNotions_Proposition5Numerics_four_N_a
import Theorems.hex_cc.hex_5f.Thm_Formalism_MainNotions_Proposition5Numerics_degIn_le_sum
import Theorems.hex_37.hex_ae.Thm_Formalism_MainNotions_Proposition5Numerics_triangular_count_le_sq
import Theorems.hex_58.hex_52.Thm_Formalism_MainNotions_Proposition5Numerics_card_idx
import Theorems.hex_41.hex_19.Thm_Formalism_MainNotions_Proposition5Numerics_J_le_card
import Theorems.hex_1a.hex_b4.Thm_Formalism_G0_WalkSharpP_card_idx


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
variable {r K J : ℕ} [NeZero J]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (p : ℕ) (hp : 2 ≤ p) (nL : ZMod J → ℕ) (dNo : TL J nL r → ℕ) (N k : ℕ) (a : ℝ) (hr : 1 ≤ r)
    (hK : K ≤ k) (hcard : Fintype.card (TL J nL r) ≤ N) (hd : ∀ x, (dNo x : ℝ) ≤ 2 * a) (ha2 : 2 ≤ a)
    (h4N : 4 * (N : ℝ) ≤ a) (hka : (k : ℝ) ≤ a) :
    (DnoOf (K := K) p nL dNo : ℝ) ≤ 2 * (N : ℝ) * ((k : ℝ) ^ 2 * (3 * Real.logb p a)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hℓ : 0 ≤ Real.logb p a := Real.logb_nonneg hp1 (by linarith)
  have hcard' : (Fintype.card (TL J nL r) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
  have hsum : ((∑ x, dNo x : ℕ) : ℝ) ≤ (N : ℝ) * (2 * a) := by
    push_cast
    calc ∑ x, (dNo x : ℝ) ≤ ∑ _x : TL J nL r, 2 * a := Finset.sum_le_sum fun x _ => hd x
      _ = (Fintype.card (TL J nL r) : ℝ) * (2 * a) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 * a) := mul_le_mul_of_nonneg_right hcard' (by linarith)
  have hterm : ∀ i : Σ j : ZMod J, Fin (nL j + r + 1),
      ((N0 K * Nat.log p (2 * degIn dNo (NSet nL i.1 i.2.val) + K - 1) : ℕ) : ℝ) ≤
        (k : ℝ) ^ 2 * (3 * Real.logb p a) := by
    intro i
    have hM : ((2 * degIn dNo (NSet nL i.1 i.2.val) + K - 1 : ℕ) : ℝ) ≤ a ^ 3 := by
      have e1 : 2 * degIn dNo (NSet nL i.1 i.2.val) + K - 1 ≤ 2 * (∑ x, dNo x) + k := by
        have := degIn_le_sum dNo (NSet nL i.1 i.2.val)
        omega
      have e2 : ((2 * degIn dNo (NSet nL i.1 i.2.val) + K - 1 : ℕ) : ℝ) ≤ ((2 * (∑ x, dNo x) + k : ℕ) : ℝ) := by
        exact_mod_cast e1
      have e3 : ((2 * (∑ x, dNo x) + k : ℕ) : ℝ) = 2 * ((∑ x, dNo x : ℕ) : ℝ) + (k : ℝ) := by push_cast; ring
      have e4 := four_N_a (N : ℝ) a (by linarith) h4N
      have e5 := sq_add_le_cube a ha2
      rw [e3] at e2
      linarith
    have l := natlog_le_three p _ a hp (by linarith) hM
    have hN0 : ((N0 K : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast triangular_count_le_sq K k hK
    rw [Nat.cast_mul]
    exact mul_le_mul hN0 l (Nat.cast_nonneg _) (by positivity)
  have hidx : (Fintype.card (Σ j : ZMod J, Fin (nL j + r + 1)) : ℝ) ≤ 2 * (N : ℝ) := by
    have h1 := card_idx (r := r) nL
    have h2 := J_le_card (r := r) nL hr
    have : Fintype.card (Σ j : ZMod J, Fin (nL j + r + 1)) ≤ 2 * N := by omega
    exact_mod_cast this
  unfold DnoOf
  rw [Nat.cast_sum]
  calc ∑ i : Σ j : ZMod J, Fin (nL j + r + 1),
        ((N0 K * Nat.log p (2 * degIn dNo (NSet nL i.1 i.2.val) + K - 1) : ℕ) : ℝ)
      ≤ ∑ _i : Σ j : ZMod J, Fin (nL j + r + 1), (k : ℝ) ^ 2 * (3 * Real.logb p a) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (Fintype.card (Σ j : ZMod J, Fin (nL j + r + 1)) : ℝ) * ((k : ℝ) ^ 2 * (3 * Real.logb p a)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (N : ℝ) * ((k : ℝ) ^ 2 * (3 * Real.logb p a)) := mul_le_mul_of_nonneg_right hidx (by positivity)
end Formalism.MainNotions.Proposition5Numerics
