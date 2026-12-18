-- Prove2me | solution 1 for BeyondLowerQuota.lemma_10_uqer_ejr_plus_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:42:20.365106+00:00
-- url     : https://prove2.me/submissions/a639460e-dff3-410e-a85c-d8c86742a72e

import Mathlib
import Definitions.hex_f9.hex_89.Def_BeyondLowerQuota_EliminationRules

namespace BLQ_T8C3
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

theorem floor_le_ceil (x : ℝ) : ⌊x⌋ ≤ ⌈x⌉ := Int.floor_le_ceil x

theorem lemma10 (E : Election V C) (Ws : ℕ → Finset C) (jstar : ℕ)
    (hrun : E.IsUQERRun Ws jstar) : ∀ j ≤ jstar, E.EJRPlus (Ws j) := by
  intro j hj
  induction j with
  | zero =>
    intro d N' hv
    exact hv.1 (by rw [hrun.1]; exact Finset.mem_univ _)
  | succ j ih =>
    have IH := ih (by omega)
    intro d N' hv
    obtain ⟨hdW, hN'sub, hN'ne, hN'lt⟩ := hv
    obtain ⟨cj, hcjv, hcjmin, hcje⟩ := run_step E hrun (show j < jstar by omega)
    by_cases hdj : d ∈ Ws j
    · -- d = cj
      have hd : d = cj := by
        by_contra hne
        apply hdW; rw [hcje]; exact Finset.mem_erase.2 ⟨hne, hdj⟩
      subst hd
      obtain ⟨i, hi⟩ := hN'ne
      have hdi : d ∈ E.A i := (mem_supp E).1 (hN'sub hi)
      have h2 := hcjv.2 i (hN'sub hi)
      have he := sat_erase E hcjv.1 i
      rw [if_pos hdi, ← hcje] at he
      have h1 := hN'lt i hi
      have hq : ⌈E.quota N'⌉ ≤ ⌈E.candQuota d⌉ :=
        Int.ceil_mono (quota_mono E (Finset.card_le_card hN'sub))
      have := floor_le_ceil (E.quota N')
      omega
    · have hex : ∃ t, d ∉ Ws t := ⟨j, hdj⟩
      have ht0j : Nat.find hex ≤ j := Nat.find_min' hex hdj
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
      have hcjx : E.IsUQViolator (Ws x) cj :=
        viol_mono E hcjv (run_anti E hrun x j (by omega) (by omega))
      have hmin := hcxmin cj hcjx
      have hq : ⌈E.quota N'⌉ ≤ ⌈E.candQuota cj⌉ :=
        Int.ceil_mono (quota_mono E ((Finset.card_le_card hN'sub).trans hmin))
      apply IH d N'
      refine ⟨hdj, hN'sub, hN'ne, fun i hi => ?_⟩
      have h1 := hN'lt i hi
      have he := sat_erase E hcjv.1 i
      rw [← hcje] at he
      by_cases hci : cj ∈ E.A i
      · rw [if_pos hci] at he
        have h2 := hcjv.2 i ((mem_supp E).2 hci)
        have := floor_le_ceil (E.quota N')
        omega
      · rw [if_neg hci] at he
        omega

end BLQ_T8C3

open BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

theorem solution (E : Election V C) (Ws : ℕ → Finset C) (jstar : ℕ)
    (hrun : E.IsUQERRun Ws jstar) : ∀ j ≤ jstar, E.EJRPlus (Ws j) :=
  BLQ_T8C3.lemma10 E Ws jstar hrun
