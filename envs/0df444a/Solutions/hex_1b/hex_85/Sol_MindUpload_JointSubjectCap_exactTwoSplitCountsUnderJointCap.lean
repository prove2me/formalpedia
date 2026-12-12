-- Prove2me | solution 1 for MindUpload.JointSubjectCap.exactTwoSplitCountsUnderJointCap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T14:24:04.928497+00:00
-- url     : https://prove2.me/submissions/668222d1-f3b5-44af-a287-030e4c47c0e9

import Mathlib

lemma aux1 (M : ℕ) : ∀ (T n : ℕ), n ≤ T*M → ∃ xs : List ℕ, xs.length = T ∧ (∀ x ∈ xs, x ≤ M) ∧ xs.sum = n := by
  intro T
  induction T with
  | zero => intro n h; exact ⟨[], rfl, by simp, by simp at h; simp [h]⟩
  | succ T ih =>
    intro n h
    rw [Nat.succ_mul] at h
    by_cases hn : n ≤ M
    · obtain ⟨xs, h1, h2, h3⟩ := ih 0 (by simp)
      refine ⟨n :: xs, by simp [h1], ?_, by simp [h3]⟩
      intro x hx; simp at hx; rcases hx with rfl | hx
      · exact hn
      · exact h2 x hx
    · obtain ⟨xs, h1, h2, h3⟩ := ih (n - M) (by omega)
      refine ⟨M :: xs, by simp [h1], ?_, by simp [h3]; omega⟩
      intro x hx; simp at hx; rcases hx with rfl | hx
      · exact le_rfl
      · exact h2 x hx

lemma aux2 (R : ℕ) : ∀ (K a b : ℕ), a + b ≤ K*R → ∃ zs : List (ℕ×ℕ), zs.length = K ∧ (∀ z ∈ zs, z.1+z.2 ≤ R) ∧ (zs.map Prod.fst).sum = a ∧ (zs.map Prod.snd).sum = b := by
  intro K
  induction K with
  | zero => intro a b h; exact ⟨[], rfl, by simp, by simp at h ⊢; omega, by simp at h ⊢; omega⟩
  | succ K ih =>
    intro a b h
    rw [Nat.succ_mul] at h
    have key : ∃ z1 z2 : ℕ, z1 + z2 ≤ R ∧ z1 ≤ a ∧ z2 ≤ b ∧ (a - z1) + (b - z2) ≤ K*R := by
      by_cases h1 : a ≤ R
      · by_cases h2 : b ≤ R - a
        · exact ⟨a, b, by omega, le_rfl, le_rfl, by omega⟩
        · exact ⟨a, R - a, by omega, le_rfl, by omega, by omega⟩
      · exact ⟨R, 0, by omega, by omega, by omega, by omega⟩
    obtain ⟨z1, z2, hz, ha, hb, hr⟩ := key
    obtain ⟨zs, h1, h2, h3, h4⟩ := ih (a - z1) (b - z2) hr
    refine ⟨(z1, z2) :: zs, by simp [h1], ?_, by simp [h3]; omega, by simp [h4]; omega⟩
    intro z hz'; simp at hz'; rcases hz' with rfl | hz'
    · exact hz
    · exact h2 z hz'

theorem solution (T E K R A B : ℕ) :
    (∃ xs ys : List ℕ, ∃ zs : List (ℕ × ℕ),
      xs.length = T ∧ ys.length = E ∧ zs.length = K ∧
      (∀ x ∈ xs, x ≤ R+1) ∧ (∀ y ∈ ys, y ≤ R+1) ∧
      (∀ z ∈ zs, z.1+z.2 ≤ R) ∧
      xs.sum + (zs.map Prod.fst).sum = A ∧
      ys.sum + (zs.map Prod.snd).sum = B) ↔
    A ≤ T*(R+1)+K*R ∧ B ≤ E*(R+1)+K*R ∧
      A+B ≤ T*(R+1)+E*(R+1)+K*R := by
  constructor
  · rintro ⟨xs, ys, zs, hx, hy, hz, hxb, hyb, hzb, hA, hB⟩
    have s1 : xs.sum ≤ T*(R+1) := by
      have := List.sum_le_card_nsmul xs (R+1) hxb
      simpa [hx] using this
    have s2 : ys.sum ≤ E*(R+1) := by
      have := List.sum_le_card_nsmul ys (R+1) hyb
      simpa [hy] using this
    have s3 : (zs.map (fun z => z.1 + z.2)).sum ≤ K*R := by
      have := List.sum_le_card_nsmul (zs.map (fun z => z.1 + z.2)) R (by
        intro x hx; simp at hx; obtain ⟨a, b, hab, rfl⟩ := hx; exact hzb _ hab)
      simpa [hz] using this
    have s4 : (zs.map (fun z => z.1 + z.2)).sum = (zs.map Prod.fst).sum + (zs.map Prod.snd).sum := by
      clear s3 hzb hA hB
      induction zs with
      | nil => simp
      | cons z zs ih => simp [ih]; ring
    have s5 : (zs.map Prod.fst).sum ≤ (zs.map (fun z => z.1 + z.2)).sum := by omega
    have s6 : (zs.map Prod.snd).sum ≤ (zs.map (fun z => z.1 + z.2)).sum := by omega
    refine ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨zs, hz1, hz2, hz3, hz4⟩ := aux2 R K (A - T*(R+1)) (B - E*(R+1)) (by
      generalize T*(R+1) = p at *
      generalize E*(R+1) = q at *
      generalize K*R = r at *
      omega)
    obtain ⟨xs, hx1, hx2, hx3⟩ := aux1 (R+1) T (A - (A - T*(R+1))) (by
      generalize T*(R+1) = p at *
      omega)
    obtain ⟨ys, hy1, hy2, hy3⟩ := aux1 (R+1) E (B - (B - E*(R+1))) (by
      generalize E*(R+1) = p at *
      omega)
    refine ⟨xs, ys, zs, hx1, hy1, hz1, hx2, hy2, hz2, ?_, ?_⟩
    · rw [hx3, hz3]; generalize T*(R+1) = p at *; omega
    · rw [hy3, hz4]; generalize E*(R+1) = p at *; omega
