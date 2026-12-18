-- Prove2me | solution 1 for BeyondLowerQuota.lemma_9_uqer_juq_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:34:14.067943+00:00
-- url     : https://prove2.me/submissions/69d7aae9-675b-4804-bec1-ae9f8555ca72

import Mathlib
import Definitions.hex_f9.hex_89.Def_BeyondLowerQuota_EliminationRules

namespace BLQ_T8C
open BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

theorem sat_mono (E : Election V C) {W W' : Finset C} (h : W ⊆ W') (i : V) :
    E.sat W i ≤ E.sat W' i := by
  unfold Election.sat
  exact Finset.card_le_card (Finset.inter_subset_inter (subset_refl _) h)

theorem sat_erase (E : Election V C) {W : Finset C} {c : C} (hc : c ∈ W) (i : V) :
    E.sat (W.erase c) i + (if c ∈ E.A i then 1 else 0) = E.sat W i := by
  unfold Election.sat
  rw [Finset.inter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨h, hc⟩)]
    have : 0 < (E.A i ∩ W).card := Finset.card_pos.2 ⟨c, Finset.mem_inter.2 ⟨h, hc⟩⟩
    omega
  · rw [Finset.erase_eq_of_notMem (fun h' => h (Finset.mem_inter.1 h').1)]
    simp

theorem sat_swap (E : Election V C) {W : Finset C} {c d : C} (hc : c ∈ W) (hd : d ∉ W)
    (i : V) :
    E.sat ((insert d W).erase c) i + (if c ∈ E.A i then 1 else 0) =
      E.sat W i + (if d ∈ E.A i then 1 else 0) := by
  rw [sat_erase E (Finset.mem_insert_of_mem hc)]
  unfold Election.sat
  split_ifs with h
  · rw [Finset.inter_insert_of_mem h,
      Finset.card_insert_of_notMem (fun h' => hd (Finset.mem_inter.1 h').2)]
  · rw [Finset.inter_insert_of_notMem h]
    simp

theorem quota_mono (E : Election V C) {N1 N2 : Finset V} (h : N1.card ≤ N2.card) :
    E.quota N1 ≤ E.quota N2 := by
  unfold Election.quota
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

theorem viol_mono (E : Election V C) {W W' : Finset C} {c : C} (h : E.IsUQViolator W' c)
    (hsub : W' ⊆ W) : E.IsUQViolator W c :=
  ⟨hsub h.1, fun i hi => lt_of_lt_of_le (h.2 i hi) (by exact_mod_cast sat_mono E hsub i)⟩

theorem mem_supp (E : Election V C) {c : C} {i : V} : i ∈ E.supporters c ↔ c ∈ E.A i := by
  simp [Election.supporters]

theorem run_step (E : Election V C) {Ws : ℕ → Finset C} {jstar : ℕ}
    (hrun : E.IsUQERRun Ws jstar) {j : ℕ} (hj : j < jstar) :
    ∃ c, E.IsUQViolator (Ws j) c ∧
      (∀ c', E.IsUQViolator (Ws j) c' → (E.supporters c).card ≤ (E.supporters c').card) ∧
      Ws (j + 1) = (Ws j).erase c :=
  (hrun.2.1 j hj).2

theorem run_anti (E : Election V C) {Ws : ℕ → Finset C} {jstar : ℕ}
    (hrun : E.IsUQERRun Ws jstar) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ jstar) :
    Ws b ⊆ Ws a := by
  induction b, hab using Nat.le_induction with
  | base => exact subset_refl _
  | succ b hab ih =>
    obtain ⟨c, -, -, he⟩ := run_step E hrun (by omega : b < jstar)
    rw [he]
    exact (Finset.erase_subset _ _).trans (ih (by omega))

theorem lemma9 (E : Election V C) (Ws : ℕ → Finset C) (jstar : ℕ)
    (hrun : E.IsUQERRun Ws jstar) : ∀ j ≤ jstar, E.JUQ (Ws j) := by
  intro j hj c d N' hw
  obtain ⟨hcv, hdW, hN'sub, hN'ne, hN'le⟩ := hw
  have hex : ∃ t, d ∉ Ws t := ⟨j, hdW⟩
  have ht0j : Nat.find hex ≤ j := Nat.find_min' hex hdW
  have ht0pos : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, hrun.1] at this
    exact this (Finset.mem_univ _)
  obtain ⟨x, hx⟩ : ∃ x, Nat.find hex = x + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hdx : d ∈ Ws x := by
    by_contra h
    exact Nat.find_min hex (show x < Nat.find hex by omega) h
  have hdx1 : d ∉ Ws (x + 1) := by rw [← hx]; exact Nat.find_spec hex
  obtain ⟨cx, hcxv, hcxmin, hcxe⟩ := run_step E hrun (show x < jstar by omega)
  have hcxd : cx = d := by
    by_contra hne
    apply hdx1
    rw [hcxe]
    exact Finset.mem_erase.2 ⟨Ne.symm hne, hdx⟩
  rw [hcxd] at hcxv hcxmin hcxe
  have hcW : c ∈ Ws j := hcv.1
  obtain ⟨i, hiN', hic⟩ : ∃ i ∈ N', c ∉ E.A i := by
    by_contra hall
    push Not at hall
    obtain ⟨i0, hi0⟩ := hN'ne
    have hci0 := hall i0 hi0
    have hdi0 : d ∈ E.A i0 := (mem_supp E).1 (hN'sub hi0)
    have hsw := sat_swap E hcW hdW i0
    rw [if_pos hci0, if_pos hdi0] at hsw
    have h1 := hN'le i0 hi0
    have h2 := hcv.2 i0 ((mem_supp E).2 hci0)
    have hsub : N' ⊆ E.supporters c := fun v hv => (mem_supp E).2 (hall v hv)
    have h3 : ⌈E.quota N'⌉ ≤ ⌈E.candQuota c⌉ :=
      Int.ceil_mono (quota_mono E (Finset.card_le_card hsub))
    have : E.sat ((insert d (Ws j)).erase c) i0 = E.sat (Ws j) i0 := by omega
    rw [this] at h1
    omega
  have hdi : d ∈ E.A i := (mem_supp E).1 (hN'sub hiN')
  have hsw := sat_swap E hcW hdW i
  rw [if_neg hic, if_pos hdi] at hsw
  have h1 := hN'le i hiN'
  have hqd : ⌈E.quota N'⌉ ≤ ⌈E.candQuota d⌉ :=
    Int.ceil_mono (quota_mono E (Finset.card_le_card hN'sub))
  have hA : (E.sat (Ws j) i : ℤ) + 1 ≤ ⌈E.candQuota d⌉ := by
    have : E.sat ((insert d (Ws j)).erase c) i = E.sat (Ws j) i + 1 := by omega
    rw [this] at h1
    push_cast at h1
    omega
  have hB : ⌈E.candQuota d⌉ ≤ (E.sat (Ws (x + 1)) i : ℤ) := by
    have h2 := hcxv.2 i ((mem_supp E).2 hdi)
    have he := sat_erase E hcxv.1 i
    rw [if_pos hdi, ← hcxe] at he
    omega
  have hjx : x + 1 + (j - (x + 1)) = j := by omega
  have hexy : ∃ t, (E.sat (Ws (x + 1 + t)) i : ℤ) < ⌈E.candQuota d⌉ :=
    ⟨j - (x + 1), by rw [hjx]; omega⟩
  have ht1spec := Nat.find_spec hexy
  have ht1le : Nat.find hexy ≤ j - (x + 1) := Nat.find_min' hexy (by rw [hjx]; omega)
  have ht1pos : Nat.find hexy ≠ 0 := by
    intro h
    rw [h, Nat.add_zero] at ht1spec
    omega
  obtain ⟨u, hu⟩ : ∃ u, Nat.find hexy = u + 1 := ⟨Nat.find hexy - 1, by omega⟩
  have hnot := Nat.find_min hexy (show u < Nat.find hexy by omega)
  push Not at hnot
  have hy1 : x + 1 + Nat.find hexy = (x + 1 + u) + 1 := by omega
  rw [hy1] at ht1spec
  obtain ⟨cy, hcyv, -, hcye⟩ := run_step E hrun (show x + 1 + u < jstar by omega)
  have hcyi : cy ∈ E.A i := by
    by_contra hn
    have he := sat_erase E hcyv.1 i
    rw [if_neg hn, ← hcye] at he
    omega
  have he := sat_erase E hcyv.1 i
  rw [if_pos hcyi, ← hcye] at he
  have h2 := hcyv.2 i ((mem_supp E).2 hcyi)
  have hcyx : E.IsUQViolator (Ws x) cy :=
    viol_mono E hcyv (run_anti E hrun x (x + 1 + u) (by omega) (by omega))
  have hmin := hcxmin cy hcyx
  have hq : ⌈E.candQuota d⌉ ≤ ⌈E.candQuota cy⌉ := Int.ceil_mono (quota_mono E hmin)
  omega

end BLQ_T8C

open BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

theorem solution (E : Election V C) (Ws : ℕ → Finset C) (jstar : ℕ)
    (hrun : E.IsUQERRun Ws jstar) : ∀ j ≤ jstar, E.JUQ (Ws j) :=
  BLQ_T8C.lemma9 E Ws jstar hrun
