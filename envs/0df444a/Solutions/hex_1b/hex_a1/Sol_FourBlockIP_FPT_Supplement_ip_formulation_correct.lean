-- Prove2me | solution 1 for FourBlockIP.FPT.Supplement.ip_formulation_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:02:28.276343+00:00
-- url     : https://prove2.me/submissions/c3b6a96c-7bb8-4842-a580-36fb5e219a7b

import Mathlib
import Definitions.hex_fa.hex_ac.Def_FourBlockIP_FPT_Supplement_FairMatching

namespace FourBlockIP.FPT.Supplement.IPFAux

open Finset

theorem distribute {α β : Type*} [DecidableEq α] [DecidableEq β] (T : Finset β) :
    ∀ (s : Finset α) (w : β → ℕ), ∑ v ∈ T, w v = s.card →
      ∃ f : α → Option β, (∀ u ∈ s, ∃ v ∈ T, f u = some v) ∧
        ∀ v ∈ T, (s.filter (fun u => f u = some v)).card = w v := by
  induction T using Finset.induction_on with
  | empty =>
    intro s w h
    have hs : s = ∅ := by
      rw [← card_eq_zero]; simpa using h.symm
    subst hs
    refine ⟨fun _ => none, ?_, ?_⟩
    · intro u hu; simp at hu
    · intro v hv; simp at hv
  | insert v0 T hv0 ih =>
    intro s w h
    rw [sum_insert hv0] at h
    obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (s := s) (n := w v0) (by omega)
    have hst : ∑ v ∈ T, w v = (s \ t).card := by
      rw [card_sdiff_of_subset hts]; omega
    obtain ⟨f', hf1, hf2⟩ := ih (s \ t) w hst
    refine ⟨fun u => if u ∈ t then some v0 else f' u, ?_, ?_⟩
    · intro u hu
      by_cases hut : u ∈ t
      · exact ⟨v0, mem_insert_self _ _, by simp [hut]⟩
      · obtain ⟨v, hv, hfv⟩ := hf1 u (mem_sdiff.mpr ⟨hu, hut⟩)
        exact ⟨v, mem_insert_of_mem hv, by simp [hut, hfv]⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl | hvT
      · rw [← htc]
        congr 1
        ext u
        simp only [mem_filter]
        constructor
        · rintro ⟨hu, h2⟩
          by_contra hut
          simp only [hut, if_false] at h2
          obtain ⟨v', hv', hfv'⟩ := hf1 u (mem_sdiff.mpr ⟨hu, hut⟩)
          rw [hfv'] at h2
          cases h2
          exact hv0 hv'
        · intro hut
          exact ⟨hts hut, by simp [hut]⟩
      · rw [← hf2 v hvT]
        congr 1
        ext u
        simp only [mem_filter, mem_sdiff]
        have hne : v0 ≠ v := fun h => hv0 (h ▸ hvT)
        by_cases hut : u ∈ t
        · simp [hut, hne]
        · simp [hut]

variable (I : FairMatchingInstance)

theorem load_eq_sum (m : Fin I.nU → Fin I.k) (v : Fin I.k) :
    I.load m v = ∑ c, I.colorCount m v c := by
  unfold FairMatchingInstance.load FairMatchingInstance.colorCount
  rw [card_eq_sum_card_fiberwise (f := I.col) (t := univ) (by intro x _; simp)]
  refine sum_congr rfl (fun c _ => ?_)
  rw [filter_filter]

theorem color_eq_sum (m : Fin I.nU → Fin I.k) (hm : I.IsLeftPerfect m) (v : Fin I.k)
    (c : Fin I.nC) :
    I.colorCount m v c = ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T),
      ((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
        (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T ∧ m u = v)).card := by
  unfold FairMatchingInstance.colorCount
  rw [card_eq_sum_card_fiberwise
    (f := fun u => (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true))
    (t := (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T)) ?_]
  · refine sum_congr rfl (fun T _ => ?_)
    rw [filter_filter]
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and]
    tauto
  · intro u hu
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
    obtain ⟨rfl, -⟩ := hu
    exact hm u

theorem sum_v (m : Fin I.nU → Fin I.k) (hm : I.IsLeftPerfect m) (c : Fin I.nC)
    (T : Finset (Fin I.k)) :
    ∑ v ∈ T, ((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
        (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T ∧ m u = v)).card =
      ((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
        (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card := by
  rw [card_eq_sum_card_fiberwise (f := m) (t := T) ?_]
  · refine sum_congr rfl (fun v _ => ?_)
    rw [filter_filter]
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and]
    tauto
  · intro u hu
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hu
    obtain ⟨-, rfl⟩ := hu
    simpa using hm u

theorem main :
    (∃ (a : Fin I.nC → Finset (Fin I.k) → Fin I.k → ℤ) (L α : Fin I.k → ℤ)
        (σ : Fin I.nC → Fin I.k → ℤ),
      (∀ v, ∑ c, ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T), a c T v
          - L v = 0) ∧
      (∀ c T, ∑ v ∈ T, a c T v =
          (((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
              (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card : ℤ)) ∧
      (∀ c v, ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T), a c T v
          - α v - σ c v = 0) ∧
      (∀ v, 0 ≤ α v ∧ α v ≤ (I.nU : ℤ)) ∧
      (∀ v, I.qMinus ≤ L v ∧ L v ≤ I.qPlus) ∧
      (∀ c T v, 0 ≤ a c T v ∧ a c T v ≤
          (((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
              (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card : ℤ)) ∧
      (∀ c v, 0 ≤ σ c v ∧ σ c v ≤ (I.ell : ℤ))) ↔ I.IsYes := by
  constructor
  · rintro ⟨a, L, α, σ, h15, h16, h17, hα, hL, ha, hσ⟩
    have hw : ∀ c T, ∑ v ∈ T, (a c T v).toNat =
        ((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
              (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card := by
      intro c T
      have h2 : ((∑ v ∈ T, (a c T v).toNat : ℕ) : ℤ) = ∑ v ∈ T, a c T v := by
        push_cast
        exact sum_congr rfl (fun v _ => Int.toNat_of_nonneg (ha c T v).1)
      exact_mod_cast h2.trans (h16 c T)
    choose F hF1 hF2 using fun c T => distribute T _ (fun v => (a c T v).toNat) (hw c T)
    have hex : ∀ u, ∃ v, F (I.col u) ((univ : Finset (Fin I.k)).filter
        (fun v => I.adj u v = true)) u = some v ∧ I.adj u v = true := by
      intro u
      obtain ⟨v, hv, hFv⟩ := hF1 (I.col u) ((univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true)) u (by simp)
      exact ⟨v, hFv, by simpa using hv⟩
    choose m hmF hmadj using hex
    have hm : I.IsLeftPerfect m := hmadj
    have hcard : ∀ c T v, v ∈ T → ((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
        (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T ∧ m u = v)).card =
        (a c T v).toNat := by
      intro c T v hv
      rw [← hF2 c T v hv]
      congr 1
      ext u
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨⟨rfl, rfl⟩, hmF u⟩
      · rintro ⟨⟨rfl, rfl⟩, h⟩
        refine ⟨rfl, rfl, ?_⟩
        rw [hmF u] at h
        exact Option.some_injective _ h
    have hcc : ∀ v c, (I.colorCount m v c : ℤ) = α v + σ c v := by
      intro v c
      rw [color_eq_sum I m hm v c, Nat.cast_sum]
      rw [show α v + σ c v = ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T),
        a c T v by linarith [h17 c v]]
      refine sum_congr rfl (fun T hT => ?_)
      rw [hcard c T v (by simpa using hT)]
      exact Int.toNat_of_nonneg (ha c T v).1
    refine ⟨m, hm, ?_, ?_⟩
    · intro v c c'
      rw [hcc, hcc]
      linarith [hσ c v, hσ c' v]
    · intro v
      have : (I.load m v : ℤ) = L v := by
        rw [load_eq_sum, Nat.cast_sum]
        rw [show L v = ∑ c, ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T),
          a c T v by linarith [h15 v]]
        refine sum_congr rfl (fun c _ => ?_)
        rw [hcc]
        linarith [h17 c v]
      rw [this]
      exact hL v
  · rintro ⟨m, hm, hfair, hload⟩
    obtain ⟨A, hA1, hA2, hA3⟩ : ∃ A : Fin I.k → ℕ, (∀ v c, A v ≤ I.colorCount m v c) ∧
        (∀ v c, (I.colorCount m v c : ℤ) - (A v : ℤ) ≤ (I.ell : ℤ)) ∧ ∀ v, A v ≤ I.nU := by
      by_cases hC : Nonempty (Fin I.nC)
      · refine ⟨fun v => univ.inf' univ_nonempty (I.colorCount m v), ?_, ?_, ?_⟩
        · intro v c
          exact inf'_le _ (mem_univ c)
        · intro v c
          obtain ⟨c', -, hc'⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin I.nC))
            (I.colorCount m v)
          simp only
          rw [hc']
          exact hfair v c c'
        · intro v
          obtain ⟨c0⟩ := hC
          refine (inf'_le _ (mem_univ c0)).trans ?_
          unfold FairMatchingInstance.colorCount
          exact (card_le_univ _).trans (by simp)
      · refine ⟨fun _ => 0, ?_, ?_, ?_⟩
        · intro v c; exact absurd ⟨c⟩ hC
        · intro v c; exact absurd ⟨c⟩ hC
        · intro v; exact Nat.zero_le _
    refine ⟨fun c T v => (((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
        (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T ∧ m u = v)).card : ℤ),
      fun v => (I.load m v : ℤ), fun v => (A v : ℤ),
      fun c v => (I.colorCount m v c : ℤ) - (A v : ℤ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals beta_reduce
    · intro v
      rw [sub_eq_zero, load_eq_sum, Nat.cast_sum]
      refine sum_congr rfl (fun c _ => ?_)
      rw [color_eq_sum I m hm v c, Nat.cast_sum]
    · intro c T
      exact_mod_cast sum_v I m hm c T
    · intro c v
      rw [color_eq_sum I m hm v c, Nat.cast_sum]
      ring
    · intro v
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast hA3 v⟩
    · intro v
      exact hload v
    · intro c T v
      refine ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (card_le_card ?_)⟩
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩
    · intro c v
      refine ⟨sub_nonneg.mpr (by exact_mod_cast hA1 v c), hA2 v c⟩

end FourBlockIP.FPT.Supplement.IPFAux

open Finset FourBlockIP.FPT.Supplement in
theorem solution (I : FourBlockIP.FPT.Supplement.FairMatchingInstance) :
    (∃ (a : Fin I.nC → Finset (Fin I.k) → Fin I.k → ℤ) (L α : Fin I.k → ℤ)
        (σ : Fin I.nC → Fin I.k → ℤ),
      (∀ v, ∑ c, ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T), a c T v
          - L v = 0) ∧
      (∀ c T, ∑ v ∈ T, a c T v =
          (((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
              (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card : ℤ)) ∧
      (∀ c v, ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T), a c T v
          - α v - σ c v = 0) ∧
      (∀ v, 0 ≤ α v ∧ α v ≤ (I.nU : ℤ)) ∧
      (∀ v, I.qMinus ≤ L v ∧ L v ≤ I.qPlus) ∧
      (∀ c T v, 0 ≤ a c T v ∧ a c T v ≤
          (((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
              (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card : ℤ)) ∧
      (∀ c v, 0 ≤ σ c v ∧ σ c v ≤ (I.ell : ℤ))) ↔ I.IsYes :=
  FourBlockIP.FPT.Supplement.IPFAux.main I
