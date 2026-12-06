-- Prove2me | solution 1 for TreeEdgeRankPC.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T22:15:04.409582+00:00
-- url     : https://prove2.me/submissions/1c0dc418-1666-4a06-be37-e350eec0cd46

import Mathlib
import Definitions.hex_5e.hex_6d.Def_TreeEdgeRankPC_GreedyAllocation
import Definitions.hex_da.hex_ec.Def_TreeEdgeRankPC_Gadgets

namespace TreeEdgeRankPC

namespace Selector


/-- The positive part of a single residual. -/
abbrev F (x : ℕ) : Multiset ℕ := Multiset.filter (0 < ·) {x}

theorem forall_mem_add (s t : Multiset ℕ) (P : ℕ → Prop) :
    (∀ x ∈ s + t, P x) ↔ (∀ x ∈ s, P x) ∧ ∀ x ∈ t, P x := by
  simp only [Multiset.mem_add]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem forall_mem_F (a : ℕ) (P : ℕ → Prop) : (∀ x ∈ F a, P x) ↔ (0 < a → P a) := by
  simp only [F, Multiset.mem_filter, Multiset.mem_singleton, and_imp]
  exact ⟨fun h ha => h a rfl ha, fun h x hx hx0 => hx ▸ h (hx ▸ hx0)⟩


theorem step_sub (e a : ℕ) (P : Multiset ℕ) (ha1 : 2 ^ e ≤ a) (ha2 : a < 2 ^ (e + 1))
    (hP : ∀ x ∈ P, 0 < x ∧ x < 2 ^ e) :
    greedyStep e (a ::ₘ P) = some (if a = 2 ^ e then P else (a - 2 ^ e) ::ₘ P) := by
  have hc1 : (a ::ₘ P).countP (2 ^ (e + 1) ≤ ·) = 0 :=
    Multiset.countP_eq_zero.2 fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · omega
      · have := hP x hx; rw [pow_succ]; omega
  have hc2 : (a ::ₘ P).countP (2 ^ e ≤ ·) = 1 := by
    rw [Multiset.countP_cons, if_pos ha1,
      Multiset.countP_eq_zero.2 fun x hx => by have := hP x hx; omega]
  unfold greedyStep
  rw [if_neg (by omega), if_pos hc2, Multiset.map_cons, if_pos ha1]
  have hmap : P.map (fun r => if 2 ^ e ≤ r then r - 2 ^ e else r) = P := by
    conv_rhs => rw [← Multiset.map_id P]
    apply Multiset.map_congr rfl
    intro x hx
    rw [if_neg (by have := hP x hx; omega)]
    rfl
  rw [hmap]
  have hfP : P.filter (0 < ·) = P := Multiset.filter_eq_self.2 fun x hx => (hP x hx).1
  congr 1
  by_cases h : a = 2 ^ e
  · rw [if_pos h, Multiset.filter_cons_of_neg _ (by omega), hfP]
  · rw [if_neg h, Multiset.filter_cons_of_pos _ (by omega), hfP]

theorem step_cov (e a : ℕ) (P : Multiset ℕ) (ha : a < 2 ^ e)
    (hP : ∀ x ∈ P, 0 < x ∧ x ≤ a) : greedyStep e (a ::ₘ P) = some P := by
  have hc : ∀ f : ℕ, 2 ^ e ≤ f → (a ::ₘ P).countP (f ≤ ·) = 0 := fun f hf =>
    Multiset.countP_eq_zero.2 fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · omega
      · have := hP x hx; omega
  have hsup : (a ::ₘ P).sup = a := by
    rw [Multiset.sup_cons]
    apply sup_eq_left.2
    exact Multiset.sup_le.2 fun x hx => (hP x hx).2
  unfold greedyStep
  rw [hc _ (by rw [pow_succ]; omega), hc _ le_rfl, if_neg (by omega), if_neg (by omega), hsup,
    Multiset.erase_cons_head]

theorem sub' (e a : ℕ) (M : Multiset ℕ) (hm : a ∈ M) (ha1 : 2 ^ e ≤ a) (ha2 : a < 2 ^ (e + 1))
    (hP : ∀ x ∈ M.erase a, 0 < x ∧ x < 2 ^ e) :
    greedyStep e M = some (if a = 2 ^ e then M.erase a else (a - 2 ^ e) ::ₘ M.erase a) := by
  conv_lhs => rw [← Multiset.cons_erase hm]
  exact step_sub e a _ ha1 ha2 hP

theorem subX (e : ℕ) (M : Multiset ℕ) (hm : 2 ^ e ∈ M)
    (hP : ∀ x ∈ M.erase (2 ^ e), 0 < x ∧ x < 2 ^ e) : greedyStep e M = some (M.erase (2 ^ e)) := by
  have h2 : 2 ^ e < 2 ^ (e + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [sub' e _ M hm le_rfl h2 hP, if_pos rfl]

theorem subK (e a : ℕ) (M : Multiset ℕ) (hm : a ∈ M) (ha1 : 2 ^ e ≤ a) (ha2 : a < 2 ^ (e + 1))
    (hne : a ≠ 2 ^ e) (hP : ∀ x ∈ M.erase a, 0 < x ∧ x < 2 ^ e) :
    greedyStep e M = some ((a - 2 ^ e) ::ₘ M.erase a) := by
  rw [sub' e a M hm ha1 ha2 hP, if_neg hne]

theorem subF (e a : ℕ) (M : Multiset ℕ) (hm : a ∈ M) (ha1 : 2 ^ e ≤ a) (ha2 : a < 2 ^ (e + 1))
    (hP : ∀ x ∈ M.erase a, 0 < x ∧ x < 2 ^ e) :
    greedyStep e M = some (M.erase a + F (a - 2 ^ e)) := by
  rw [sub' e a M hm ha1 ha2 hP]
  congr 1
  by_cases h : a = 2 ^ e
  · rw [if_pos h, h, Nat.sub_self]; simp
  · rw [if_neg h, F, Multiset.filter_singleton, if_pos (by omega), add_comm, Multiset.singleton_add]

theorem cov' (e a : ℕ) (M : Multiset ℕ) (hm : a ∈ M) (ha : a < 2 ^ e)
    (hP : ∀ x ∈ M.erase a, 0 < x ∧ x ≤ a) : greedyStep e M = some (M.erase a) := by
  conv_lhs => rw [← Multiset.cons_erase hm]
  exact step_cov e a _ ha hP

theorem rs (n c : ℕ) (M : Multiset ℕ) :
    runClocksN (n + 1) c M = (greedyStep c M).bind (runClocksN n (c - 1)) := rfl

theorem run15 (e : ℕ) (he : 14 ≤ e) (M : Multiset ℕ) : runClocks e (e - 14) M = runClocksN 15 e M := by
  unfold runClocks; congr 1; omega

theorem pw (e j : ℕ) (he : 14 ≤ e) (hj : j ≤ 14) : 2 ^ (e - j) = 2 ^ (14 - j) * 2 ^ (e - 14) := by
  rw [← pow_add]; congr 1; omega

theorem selector_eq (e : ℕ) (u : Fin 6 → ℕ) (v : Fin 4 → ℕ) : selector e u v =
    [2 ^ (e - 1) + 2 ^ (e - 14), 2 ^ (e - 2) + 2 ^ (e - 14), 2 ^ (e - 3) + u 0, 2 ^ (e - 4) + u 1,
     2 ^ (e - 5) + u 2, 2 ^ (e - 6) + u 3, 2 ^ (e - 7) + u 4, 2 ^ (e - 8) + u 5,
     2 ^ (e - 11) + v 0, 2 ^ (e - 12) + v 1, 2 ^ (e - 13) + v 2, 2 ^ (e - 14) + v 3] := by
  simp [selector, List.finRange_succ, Nat.sub_sub]

theorem pos_eq6 (u : Fin 6 → ℕ) : positives u = F (u 0) + F (u 1) + F (u 2) + F (u 3) + F (u 4) + F (u 5) := by
  rw [positives, show List.finRange 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.map_cons, List.map_nil, ← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add,
    Multiset.filter_add, add_zero, add_assoc, F]

theorem pos_eq4 (u : Fin 4 → ℕ) : positives u = F (u 0) + F (u 1) + F (u 2) + F (u 3) := by
  rw [positives, show List.finRange 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, ← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add,
    Multiset.filter_add, add_zero, add_assoc, F]

end Selector

open Selector in
set_option maxHeartbeats 4000000 in
theorem lemma_4_9 (e : ℕ) (he : 16 ≤ e) (u : Fin 6 → ℕ) (v : Fin 4 → ℕ)
    (hu : ∀ j, u j < 2 ^ (e - 14)) (hv : ∀ k, v k < 2 ^ (e - 14))
    (R : Multiset ℕ) (hR : ∀ r ∈ R, 0 < r ∧ r < 2 ^ (e - 14)) :
    runClocks e (e - 14) ((selector e u v : Multiset ℕ) + (sigH e : Multiset ℕ) + R) =
        some (R + positives u) ∧
    runClocks e (e - 14) ((selector e u v : Multiset ℕ) + (sigL e : Multiset ℕ) + R) =
        some (R + positives v) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ (e - 14) := ⟨_, rfl⟩
  have tpos : 0 < t := by rw [ht]; positivity
  have he14 : (14 : ℕ) ≤ e := by omega
  have p0 : 2 ^ e = 16384 * t := by
    have := pw e 0 he14 (by omega); rw [Nat.sub_zero] at this; rw [this, ← ht]; norm_num
  have q0 : 2 ^ (e + 1) = 32768 * t := by rw [pow_succ, p0]; ring
  have p1 : 2 ^ (e - 1) = 8192 * t := by rw [pw e 1 he14 (by omega), ← ht]; norm_num
  have q1 : 2 ^ (e - 1 + 1) = 16384 * t := by rw [pow_succ, p1]; ring
  have p2 : 2 ^ (e - 2) = 4096 * t := by rw [pw e 2 he14 (by omega), ← ht]; norm_num
  have q2 : 2 ^ (e - 2 + 1) = 8192 * t := by rw [pow_succ, p2]; ring
  have p3 : 2 ^ (e - 3) = 2048 * t := by rw [pw e 3 he14 (by omega), ← ht]; norm_num
  have q3 : 2 ^ (e - 3 + 1) = 4096 * t := by rw [pow_succ, p3]; ring
  have p4 : 2 ^ (e - 4) = 1024 * t := by rw [pw e 4 he14 (by omega), ← ht]; norm_num
  have q4 : 2 ^ (e - 4 + 1) = 2048 * t := by rw [pow_succ, p4]; ring
  have p5 : 2 ^ (e - 5) = 512 * t := by rw [pw e 5 he14 (by omega), ← ht]; norm_num
  have q5 : 2 ^ (e - 5 + 1) = 1024 * t := by rw [pow_succ, p5]; ring
  have p6 : 2 ^ (e - 6) = 256 * t := by rw [pw e 6 he14 (by omega), ← ht]; norm_num
  have q6 : 2 ^ (e - 6 + 1) = 512 * t := by rw [pow_succ, p6]; ring
  have p7 : 2 ^ (e - 7) = 128 * t := by rw [pw e 7 he14 (by omega), ← ht]; norm_num
  have q7 : 2 ^ (e - 7 + 1) = 256 * t := by rw [pow_succ, p7]; ring
  have p8 : 2 ^ (e - 8) = 64 * t := by rw [pw e 8 he14 (by omega), ← ht]; norm_num
  have q8 : 2 ^ (e - 8 + 1) = 128 * t := by rw [pow_succ, p8]; ring
  have p9 : 2 ^ (e - 9) = 32 * t := by rw [pw e 9 he14 (by omega), ← ht]; norm_num
  have q9 : 2 ^ (e - 9 + 1) = 64 * t := by rw [pow_succ, p9]; ring
  have p10 : 2 ^ (e - 10) = 16 * t := by rw [pw e 10 he14 (by omega), ← ht]; norm_num
  have q10 : 2 ^ (e - 10 + 1) = 32 * t := by rw [pow_succ, p10]; ring
  have p11 : 2 ^ (e - 11) = 8 * t := by rw [pw e 11 he14 (by omega), ← ht]; norm_num
  have q11 : 2 ^ (e - 11 + 1) = 16 * t := by rw [pow_succ, p11]; ring
  have p12 : 2 ^ (e - 12) = 4 * t := by rw [pw e 12 he14 (by omega), ← ht]; norm_num
  have q12 : 2 ^ (e - 12 + 1) = 8 * t := by rw [pow_succ, p12]; ring
  have p13 : 2 ^ (e - 13) = 2 * t := by rw [pw e 13 he14 (by omega), ← ht]; norm_num
  have q13 : 2 ^ (e - 13 + 1) = 4 * t := by rw [pow_succ, p13]; ring
  have p14 : 2 ^ (e - 14) = 1 * t := by rw [pw e 14 he14 (by omega), ← ht]; norm_num
  have q14 : 2 ^ (e - 14 + 1) = 2 * t := by rw [pow_succ, p14]; ring
  have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2; have hu3 := hu 3; have hu4 := hu 4; have hu5 := hu 5
  have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2; have hv3 := hv 3
  rw [run15 e (by omega), run15 e (by omega)]
  simp only [selector_eq, sigH, sigL, ← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_add, Multiset.zero_add, pos_eq6, pos_eq4]
  constructor
  · -- signal H
    rw [rs, subX (e) _ ?_ ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subK (e - 1) (2 ^ (e - 1) + 2 ^ (e - 14)) _ ?_ (by omega) (by omega) (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subK (e - 2) (2 ^ (e - 2) + 2 ^ (e - 14)) _ ?_ (by omega) (by omega) (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subF (e - 3) (2 ^ (e - 3) + u 0) _ ?_ (by omega) (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subF (e - 4) (2 ^ (e - 4) + u 1) _ ?_ (by omega) (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subF (e - 5) (2 ^ (e - 5) + u 2) _ ?_ (by omega) (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subF (e - 6) (2 ^ (e - 6) + u 3) _ ?_ (by omega) (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subF (e - 7) (2 ^ (e - 7) + u 4) _ ?_ (by omega) (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subF (e - 8) (2 ^ (e - 8) + u 5) _ ?_ (by omega) (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, cov' (e - 9) (2 ^ (e - 11) + v 0) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, cov' (e - 10) (2 ^ (e - 12) + v 1) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, cov' (e - 11) (2 ^ (e - 13) + v 2) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [Multiset.cons_swap (2 ^ (e - 14)) (2 ^ (e - 14) + v 3),
      Multiset.cons_swap (2 ^ (e - 14)) (2 ^ (e - 14) + v 3)]
    rw [rs, cov' (e - 12) (2 ^ (e - 14) + v 3) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, cov' (e - 13) (2 ^ (e - 14)) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subX (e - 14) _ ?_ ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    · simp only [runClocksN, add_assoc]
    all_goals (first | rfl | (simp; done) | ((try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); simp only [Multiset.forall_mem_cons, forall_mem_add, forall_mem_F]; (repeat' apply And.intro); all_goals (first | omega | (intro x hx; have := hR x hx; omega))))
  · -- signal L
    rw [rs, cov' (e) (2 ^ (e - 1) + 2 ^ (e - 14)) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, cov' (e - 1) (2 ^ (e - 2) + 2 ^ (e - 14)) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, cov' (e - 2) (2 ^ (e - 3) + u 0) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, cov' (e - 3) (2 ^ (e - 4) + u 1) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, cov' (e - 4) (2 ^ (e - 5) + u 2) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, cov' (e - 5) (2 ^ (e - 6) + u 3) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, cov' (e - 6) (2 ^ (e - 7) + u 4) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, cov' (e - 7) (2 ^ (e - 8) + u 5) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, cov' (e - 8) (2 ^ (e - 9) + 2 ^ (e - 10) + 1) _ ?_ (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subK (e - 9) (2 ^ (e - 9) + 2 ^ (e - 10)) _ ?_ (by omega) (by omega) (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subX (e - 10) _ ?_ ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subF (e - 11) (2 ^ (e - 11) + v 0) _ ?_ (by omega) (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subF (e - 12) (2 ^ (e - 12) + v 1) _ ?_ (by omega) (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subF (e - 13) (2 ^ (e - 13) + v 2) _ ?_ (by omega) (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    rw [rs, subF (e - 14) (2 ^ (e - 14) + v 3) _ ?_ (by omega) (by omega) ?_, Option.bind_some]; (((try simp only [Nat.sub_sub, Nat.reduceAdd, add_tsub_cancel_left]); (try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); (try simp only [Multiset.cons_add])))
    · simp only [runClocksN, add_assoc]
    all_goals (first | rfl | (simp; done) | ((try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); simp only [Multiset.forall_mem_cons, forall_mem_add, forall_mem_F]; (repeat' apply And.intro); all_goals (first | omega | (intro x hx; have := hR x hx; omega))))

end TreeEdgeRankPC

open TreeEdgeRankPC in
theorem solution (e : ℕ) (he : 16 ≤ e) (u : Fin 6 → ℕ) (v : Fin 4 → ℕ)
    (hu : ∀ j, u j < 2 ^ (e - 14)) (hv : ∀ k, v k < 2 ^ (e - 14))
    (R : Multiset ℕ) (hR : ∀ r ∈ R, 0 < r ∧ r < 2 ^ (e - 14)) :
    runClocks e (e - 14) ((selector e u v : Multiset ℕ) + (sigH e : Multiset ℕ) + R) =
        some (R + positives u) ∧
    runClocks e (e - 14) ((selector e u v : Multiset ℕ) + (sigL e : Multiset ℕ) + R) =
        some (R + positives v) :=
  TreeEdgeRankPC.lemma_4_9 e he u v hu hv R hR
