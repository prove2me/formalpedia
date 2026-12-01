-- Prove2me | solution 1 for VehicleSharePricing.Static.eq_6
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:53:59.641976+00:00
-- url     : https://prove2.me/submissions/73c2088f-3820-4e49-8d76-85fadca9bc8d

import Definitions.hex_0a.hex_3c.Def_VehicleSharePricing_Static_Availability
import Definitions.hex_25.hex_eb.Def_VehicleSharePricing_Static_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_ea.hex_f3.Thm_VehicleSharePricing_Static_eq_5

namespace VehicleSharePricing.Static

/-- Equation (6) and the bounds that follow it, proof of Theorem 2, p. 9: under a quantile
policy `q` with balanced flows that induces a strongly connected network, with `λ/μ` its
workload, for every `i = 1, …, K` and every location `l`,
`α(K − i + 1) = (K − i + 1) / (N + K − i + (λ/μ)[1 − α(K − i)])` and
`0 ≤ α(K − i) ≤ (K − i)/(N + K − i − 1)`, the upper bound written as
`α(K − i) (N + K − i − 1) ≤ K − i`. -/
theorem _root_.solution {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
    (P : Instance L) (q : L → L → ℝ) (hq : IsQuantile P q) (hbal : Balanced P q)
    (hconn : InducesStronglyConnected P q) (r : L → ℝ) (hr : IsTrafficSolution P q r)
    (K i : ℕ) (hi : 1 ≤ i) (hiK : i ≤ K) (l : L) :
    availability P q r (K - i + 1) l =
        ((K - i : ℕ) + 1 : ℝ) / ((Fintype.card L : ℝ) + ((K - i : ℕ) : ℝ) +
          workload P q * (1 - availability P q r (K - i) l)) ∧
      0 ≤ availability P q r (K - i) l ∧
      availability P q r (K - i) l * ((Fintype.card L : ℝ) + ((K - i : ℕ) : ℝ) - 1) ≤
        ((K - i : ℕ) : ℝ) := by
  classical
  have zeroAvailAt (l : L) : availability P q r 0 l = 0 := by
    unfold availability pfBusyProb
    apply Finset.sum_eq_zero
    intro z hz
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hz
    have hm' := (Finset.mem_filter.mp hm).1
    have ht := Fintype.mem_piFinset.mp hm' (Sum.inl l)
    have hlt : z (Sum.inl l) < 1 := Finset.mem_range.mp ht
    omega
  have zeroAvail := zeroAvailAt l
  have terms (a b : L) : 0 ≤ P.demand a b * q a b / P.rate a b := by
    by_cases hd : 0 < P.demand a b
    · exact div_nonneg (mul_nonneg hd.le (hq a b hd).1) (P.rate_pos a b hd).le
    · have h0 := le_antisymm (le_of_not_gt hd) (P.demand_nonneg a b)
      simp [h0]
  have hw : 0 ≤ workload P q := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => terms a b
  have hn : (1:ℝ) ≤ Fintype.card L := by
    exact_mod_cast Fintype.card_pos (α := L)
  have bound (j : ℕ) : 0 ≤ availability P q r j l ∧
      availability P q r j l ≤ 1 ∧
      availability P q r j l * ((Fintype.card L : ℝ) + (j:ℝ) - 1) ≤ j := by
    induction j with
    | zero => rw [zeroAvail]; simp
    | succ j ih =>
      have hc : (1:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast Nat.succ_pos j
      have he := eq_5 P q hq hbal hconn r hr (j+1) (Nat.succ_pos j) l
      rw [Nat.add_sub_cancel] at he
      rw [he]
      have hW := mul_nonneg hw (sub_nonneg.mpr ih.2.1)
      have hd : 0 < ((j+1:ℕ):ℝ)+(Fintype.card L:ℝ)-1+
          workload P q*(1-availability P q r j l) := by linarith
      have hp := div_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans hc) hd.le
      refine ⟨hp,(div_le_iff₀ hd).mpr (by linarith),?_⟩
      calc
        _ ≤ (((j+1:ℕ):ℝ)/(((j+1:ℕ):ℝ)+(Fintype.card L:ℝ)-1+
              workload P q*(1-availability P q r j l))) *
              (((j+1:ℕ):ℝ)+(Fintype.card L:ℝ)-1+
              workload P q*(1-availability P q r j l)) :=
          mul_le_mul_of_nonneg_left (by linarith) hp
        _ = _ := div_mul_cancel₀ _ hd.ne'
  refine ⟨?_,(bound (K-i)).1,(bound (K-i)).2.2⟩
  have he := eq_5 P q hq hbal hconn r hr (K-i+1) (Nat.succ_pos _) l
  rw [Nat.add_sub_cancel] at he
  rw [he]
  push_cast
  ring_nf


end VehicleSharePricing.Static
