-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.gradNPf_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:47:38.185075+00:00
-- url     : https://prove2.me/submissions/46f860e6-16c5-4df2-ad60-c7c7872b6289

import Mathlib
import Definitions.hex_8d.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC
import Theorems.hex_c7.hex_2e.Thm_Formalism_MainNotions_N_Ln34_gradNPf_unit_one_add
import Theorems.hex_32.hex_d1.Thm_Formalism_MainNotions_N_Ln34_gradNPf_unit_nat
import Theorems.hex_4f.hex_31.Thm_Formalism_MainNotions_N_Ln34_gradNPf_lte
import Theorems.hex_5e.hex_da.Thm_Formalism_MainNotions_N_Ln34_gradNPf_sum_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.N.Ln34
open Finset
section GradNPfVal
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)
private theorem exists_one_add_pow_eq_one_add_mul_add_sq (a : O) (i : ℕ) :
    ∃ b : O, (1 + a) ^ i = 1 + (i : O) * a + a ^ 2 * b := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨(i : O) + b + b * a, by rw [pow_succ, hb]; push_cast; ring⟩
private theorem exists_geom_sum_one_add_eq_natCast_add_mul (a : O) (n : ℕ) :
    ∃ C : O, ∑ i ∈ range n, (1 + a) ^ i = (n : O) + a * C := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨b, hb⟩ := exists_one_add_pow_eq_one_add_mul_add_sq a n
    exact ⟨C + n + a * b, by rw [sum_range_succ, hC, hb]; push_cast; ring⟩
end GradNPfVal
end Formalism.MainNotions.N.Ln34
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Finset
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)
include hι hR
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (l : ℕ) [hp : Fact l.Prime] (hl2 : l ≠ 2) (hl : v (l : L) = 1)
    (x t : O) (ht : IsUnit t) (hxt : x - 1 = (l : O) * t) (s : ℕ) (hs : s ≠ 0) (hsl : ¬ l ∣ s)
    (N : ℕ) : ∃ a : O, (l : O) ^ (N + padicValNat l N.factorial) =
      a * ∏ y ∈ Ico 1 (N + 1), ((x ^ s) ^ y - 1) := by
  have lte_isUnit_add_mul_lemma_5 {L : Type _} {O : Type _} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L) (hinj : Function.Injective ι)
      (hRR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x) (lO s c : O) (hl : v (ι lO) = 1)
      (hs : IsUnit s) : IsUnit (s + lO * c) := by
    obtain ⟨u, rfl⟩ := hs
    have h : (u : O) + lO * c = u * (1 + lO * (c * ↑u⁻¹)) := by
      linear_combination (-(lO * c)) * Units.mul_inv u
    rw [h]
    exact u.isUnit.mul (gradNPf_unit_one_add v ι hinj hRR lO _ hl)
  have lte_pow_coprime_step_lemma_6 {L : Type _} {O : Type _} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L) (hinj : Function.Injective ι)
      (hRR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x) (l : ℕ) [hp : Fact l.Prime]
      (hl : v (l : L) = 1) (x t : O) (ht : IsUnit t) (hxt : x - 1 = (l : O) * t) (s : ℕ)
      (hs : ¬ l ∣ s) : ∃ ε : O, IsUnit ε ∧ x ^ s - 1 = (l : O) * ε := by
    have hlO : v (ι (l : O)) = 1 := by rw [_root_.map_natCast]; exact hl
    obtain ⟨C, hC⟩ := exists_geom_sum_one_add_eq_natCast_add_mul (x - 1) s
    have e : 1 + (x - 1) = x := by ring
    rw [e, hxt] at hC
    have hsu : IsUnit (s : O) := gradNPf_unit_nat v ι hinj hRR l hp.out hl s hs
    refine ⟨t * ((s : O) + (l : O) * (t * C)),
      ht.mul (lte_isUnit_add_mul_lemma_5 v ι hinj hRR _ _ _ hlO hsu), ?_⟩
    rw [← geom_sum_mul, hC, hxt]
    ring
  obtain ⟨ε0, hε0, he0⟩ := lte_pow_coprime_step_lemma_6 v ι hι hR l hl x t ht hxt s hsl
  have key : ∀ n : ℕ, ∃ E : O, IsUnit E ∧ ∏ y ∈ Ico 1 (n + 1), ((x ^ s) ^ y - 1) =
      (l : O) ^ (∑ y ∈ Ico 1 (n + 1), (1 + padicValNat l y)) * E := by
    intro n
    induction n with
    | zero => exact ⟨1, isUnit_one, by simp⟩
    | succ n ih =>
      obtain ⟨E, hE, hEq⟩ := ih
      obtain ⟨ε, hε, he⟩ := gradNPf_lte v ι hι hR l hl2 hl (x ^ s) ε0 hε0 he0
        (n + 1) (Nat.succ_ne_zero n)
      refine ⟨E * ε, hE.mul hε, ?_⟩
      rw [prod_Ico_succ_top (by omega : 1 ≤ n + 1), sum_Ico_succ_top (by omega : 1 ≤ n + 1),
        hEq, he]
      ring
  obtain ⟨E, hE, hEq⟩ := key N
  obtain ⟨u, rfl⟩ := hE
  refine ⟨↑u⁻¹, ?_⟩
  rw [hEq, gradNPf_sum_val l N]
  linear_combination (-((l : O) ^ (N + padicValNat l N.factorial))) * Units.inv_mul u
end Formalism.MainNotions.N.Ln34
