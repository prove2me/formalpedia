-- Prove2me | solution 1 for MatMulPolyBarrier.Operational.definition_5_5_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:54:11.015581+00:00
-- url     : https://prove2.me/submissions/fb48c9d4-ac64-4454-8124-dc8da3d322ba

import Mathlib
import Definitions.hex_48.hex_55.Def_MatMulPolyBarrier_Operational_FExpr
import Definitions.hex_5b.hex_e5.Def_MatMulPolyBarrier_Operational_Fstar

set_option autoImplicit false

open MatMulPolyBarrier MatMulPolyBarrier.Operational

/-- Definition 5.5(i), p. 38: the value of `F⋆_θ(d₁, d₂, d₃)` does not depend on the choice of the
indices: for every admissible triple `d` and every choice of distinct indices `i, j, k` with
`d i, d j ≤ d k` and `A_i ≤ A_j`, the formula `A_i^{1 − p_i} (θ_j A_i + (1 − θ_j) A_j)^{p_i}` gives the
value of `F⋆_θ(d)` (which the definition computes with one fixed choice). -/
theorem solution (θ : Fin 3 → ℝ) (hθ : InTheta θ) (d : Fin 3 → ℝ)
    (hd : IsAdmissible (d 0) (d 1) (d 2)) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hdi : d i ≤ d k) (hdj : d j ≤ d k) (hA : Acoord θ d i ≤ Acoord θ d j) :
    FstarTriple θ d =
      Acoord θ d i ^ (1 - pExp θ i) *
        (θ j * Acoord θ d i + (1 - θ j) * Acoord θ d j) ^ pExp θ i := by
  obtain ⟨hpos, hsum⟩ := hθ
  obtain ⟨hd0, hd1, hd2, hmax⟩ := hd
  have c0 : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
  have c1 : ∀ a b c a' b' : Fin 3, a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c → b' ≠ c →
      (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by decide
  have c2 : ∀ a b c c' : Fin 3, a ≠ b → a ≠ c → b ≠ c → c' ≠ c →
      ∃ t, t ≠ c ∧ t ≠ c' ∧ ((a = t ∧ b = c') ∨ (a = c' ∧ b = t)) := by decide
  have c3 : ∀ t t' c c' : Fin 3, c ≠ c' → t ≠ c → t ≠ c' → t' ≠ c → t' ≠ c' → t = t' := by decide
  have c5 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ s, s = a ∨ s = b ∨ s = c := by decide
  have c6 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨
      (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by decide
  have c4 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → d a + d b + d c = d 0 + d 1 + d 2 := by
    intro a b c hab hac hbc
    rcases c6 a b c hab hac hbc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring
  have hd1' : ∀ s, 1 ≤ d s := by
    intro s
    rcases c0 s with rfl | rfl | rfl <;> assumption
  have hlt : ∀ s, θ s < 1 := by
    intro s
    have h0 := hpos 0
    have h1 := hpos 1
    have h2 := hpos 2
    rcases c0 s with rfl | rfl | rfl <;> linarith
  have hle_max : ∀ s, d s ≤ max (max (d 0) (d 1)) (d 2) := by
    intro s
    rcases c0 s with rfl | rfl | rfl
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_right _ _
  have hA1 : ∀ s, 1 ≤ Acoord θ d s := by
    intro s
    unfold Acoord
    rw [le_div_iff₀ (sub_pos.mpr (hlt s))]
    linarith [hd1' s]
  have hAeq1 : ∀ s, Acoord θ d s = 1 → d s = 1 := by
    intro s h
    unfold Acoord at h
    rw [div_eq_one_iff_eq (sub_pos.mpr (hlt s)).ne'] at h
    linarith
  have hAt1 : ∀ s, d s = 1 → Acoord θ d s = 1 := by
    intro s h
    unfold Acoord
    rw [h]
    exact div_self (sub_pos.mpr (hlt s)).ne'
  let F : Fin 3 → Fin 3 → ℝ := fun a b =>
    Acoord θ d a ^ (1 - pExp θ a) * (θ b * Acoord θ d a + (1 - θ b) * Acoord θ d b) ^ pExp θ a
  have hFeq : ∀ a b, Acoord θ d a = Acoord θ d b → F a b = Acoord θ d a := by
    intro a b h
    have hApos : 0 < Acoord θ d a := lt_of_lt_of_le one_pos (hA1 a)
    show Acoord θ d a ^ (1 - pExp θ a) * (θ b * Acoord θ d a + (1 - θ b) * Acoord θ d b) ^ pExp θ a
      = Acoord θ d a
    rw [← h, show θ b * Acoord θ d a + (1 - θ b) * Acoord θ d a = Acoord θ d a by ring,
      ← Real.rpow_add hApos, sub_add_cancel, Real.rpow_one]
  have hFone : ∀ t b, d t = 1 → F t b = d b ^ pExp θ t := by
    intro t b ht
    show Acoord θ d t ^ (1 - pExp θ t) * (θ b * Acoord θ d t + (1 - θ b) * Acoord θ d b) ^ pExp θ t
      = d b ^ pExp θ t
    have hne : (1 - θ b) ≠ 0 := (sub_pos.mpr (hlt b)).ne'
    have hb : θ b * 1 + (1 - θ b) * Acoord θ d b = d b := by
      unfold Acoord
      field_simp <;> ring
    rw [hAt1 t ht, Real.one_rpow, one_mul, hb]
  have hval : ∀ a b c' t : Fin 3, Acoord θ d a ≤ Acoord θ d b → d t = 1 →
      ((a = t ∧ b = c') ∨ (a = c' ∧ b = t)) → F a b = d c' ^ pExp θ t := by
    intro a b c' t hab ht hcase
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact hFone t c' ht
    · rw [h1, h2] at hab ⊢
      have hAt : Acoord θ d t = 1 := hAt1 t ht
      have hAa : Acoord θ d c' = 1 := le_antisymm (hab.trans hAt.le) (hA1 c')
      rw [hFeq c' t (hAa.trans hAt.symm), hAa, hAeq1 c' hAa, Real.one_rpow]
  have hk0 : ∀ s, d s ≤ d (maxIdx d) := by
    intro s
    unfold maxIdx
    split_ifs with h1 h2
    · rcases c0 s with rfl | rfl | rfl
      · exact le_rfl
      · exact h1.1
      · exact h1.2
    · simp only [not_and_or, not_le] at h1
      rcases c0 s with rfl | rfl | rfl
      · rcases h1 with h | h <;> linarith
      · exact le_rfl
      · exact h2
    · simp only [not_and_or, not_le] at h1
      rw [not_le] at h2
      rcases c0 s with rfl | rfl | rfl
      · rcases h1 with h | h <;> linarith
      · exact h2.le
      · exact le_rfl
  have hdist0 : idxI θ d ≠ maxIdx d ∧ idxJ θ d ≠ maxIdx d ∧ idxI θ d ≠ idxJ θ d := by
    have key : ∀ m : Fin 3, m + 1 ≠ m ∧ m + 2 ≠ m ∧ m + 1 ≠ m + 2 ∧ m + 2 ≠ m + 1 := by decide
    unfold idxI idxJ
    split_ifs
    · exact ⟨(key _).1, (key _).2.1, (key _).2.2.1⟩
    · exact ⟨(key _).2.1, (key _).1, (key _).2.2.2⟩
  have hAij0 : Acoord θ d (idxI θ d) ≤ Acoord θ d (idxJ θ d) := by
    unfold idxI idxJ
    split_ifs with h
    · exact h
    · exact (not_le.mp h).le
  have hkmax : ∀ s, d s ≤ d k := by
    intro s
    rcases c5 i j k hij hik hjk s with h | h | h <;> rw [h]
    · exact hdi
    · exact hdj
  obtain ⟨hne1, hne2, hne3⟩ := hdist0
  show F (idxI θ d) (idxJ θ d) = F i j
  by_cases hkk : k = maxIdx d
  · have hne1' : idxI θ d ≠ k := by rw [hkk]; exact hne1
    have hne2' : idxJ θ d ≠ k := by rw [hkk]; exact hne2
    rcases c1 i j k (idxI θ d) (idxJ θ d) hij hik hjk hne3 hne1' hne2' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · have hAeq : Acoord θ d (idxI θ d) = Acoord θ d (idxJ θ d) :=
        le_antisymm hAij0 (by rw [← h1, ← h2]; exact hA)
      rw [hFeq _ _ hAeq, h1, h2, hFeq _ _ hAeq.symm]
      exact hAeq
  · have hdk : d k = d (maxIdx d) := le_antisymm (hk0 k) (hkmax _)
    obtain ⟨t, ht1, ht2, hcase⟩ := c2 i j k (maxIdx d) hij hik hjk (Ne.symm hkk)
    obtain ⟨t', ht1', ht2', hcase'⟩ := c2 (idxI θ d) (idxJ θ d) (maxIdx d) k hne3 hne1 hne2 hkk
    have htt : t' = t := c3 t' t k (maxIdx d) hkk ht2' ht1' ht1 ht2
    rw [htt] at hcase'
    have hsum3 := c4 t k (maxIdx d) ht1 ht2 hkk
    have hM : max (max (d 0) (d 1)) (d 2) = d k :=
      le_antisymm (max_le (max_le (hkmax 0) (hkmax 1)) (hkmax 2)) (hle_max k)
    have ht : d t = 1 := by linarith
    rw [hval _ _ _ _ hAij0 ht hcase', hval _ _ _ _ hA ht hcase, hdk]
