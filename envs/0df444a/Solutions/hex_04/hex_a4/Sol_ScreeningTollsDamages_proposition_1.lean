-- Prove2me | solution 1 for ScreeningTollsDamages.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:07:33.940484+00:00
-- url     : https://prove2.me/submissions/4a9003f3-28ad-4122-be28-4394720418e8

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism

open MeasureTheory

namespace ScreeningTollsDamages.P1Aux
open ScreeningTollsDamages ScreeningTollsDamages.Mechanism

theorem util_eq (M : Mechanism) (p q : ℝ × ℝ) :
    M.util p q = if M.good q = some Good.A then M.qual q * p.1 - M.toll q
      else if M.good q = some Good.B then M.qual q * p.2 - M.toll q else 0 := by
  unfold Mechanism.util
  rcases h : M.good q with _ | g
  · simp
  · cases g <;> simp [Mechanism.value]

theorem paid_eq (M : Mechanism) (q : ℝ × ℝ) :
    M.paid q = if M.good q = some Good.A then M.toll q
      else if M.good q = some Good.B then M.toll q else 0 := by
  unfold Mechanism.paid
  rcases h : M.good q with _ | g
  · simp
  · cases g <;> simp

theorem memT {b a : ℝ} : (a, b) ∈ Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ) ↔ a ∈ Set.Icc (0:ℝ) 1 := by
  simp [Set.mem_prod]

section
variable {b : ℝ} {M : Mechanism} {a : ℝ}

theorem uA (hA : M.good (a, b) = some Good.A) (p : ℝ × ℝ) :
    M.util p (a, b) = M.qual (a, b) * p.1 - M.toll (a, b) := by
  rw [util_eq]; simp [hA]

theorem uB (hB : M.good (a, b) = some Good.B) (p : ℝ × ℝ) :
    M.util p (a, b) = M.qual (a, b) * p.2 - M.toll (a, b) := by
  rw [util_eq]; simp [hB]

theorem uN (hN : M.good (a, b) = none) (p : ℝ × ℝ) : M.util p (a, b) = 0 := by
  rw [util_eq]; simp [hN]

theorem sub_A (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) {a a' : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (ha' : a' ∈ Set.Icc (0:ℝ) 1)
    (hA : M.good (a, b) = some Good.A) :
    M.util (a, b) (a, b) + M.qual (a, b) * (a' - a) ≤ M.util (a', b) (a', b) := by
  have h := hIC (a', b) (memT.2 ha') (a, b) (memT.2 ha)
  rw [uA hA] at h ⊢
  simp only at h ⊢
  linarith

theorem B_le (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) {a a' : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (ha' : a' ∈ Set.Icc (0:ℝ) 1)
    (hB : M.good (a, b) = some Good.B) :
    M.util (a, b) (a, b) ≤ M.util (a', b) (a', b) := by
  have h := hIC (a', b) (memT.2 ha') (a, b) (memT.2 ha)
  rw [uB hB] at h ⊢
  simpa using h

theorem V_nonneg (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ M.util (a, b) (a, b) := hIR _ (memT.2 ha)

theorem wf (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ M.toll (a, b) ∧ 0 ≤ M.qual (a, b) ∧ M.qual (a, b) ≤ 1 := hW.1 _ (memT.2 ha)

theorem V_mono (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) {a a' : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (ha' : a' ∈ Set.Icc (0:ℝ) 1) (h : a ≤ a') :
    M.util (a, b) (a, b) ≤ M.util (a', b) (a', b) := by
  rcases hg : M.good (a, b) with _ | g
  · rw [uN hg]; exact V_nonneg hIR ha'
  · cases g
    · have := sub_A hIC ha ha' hg
      have := (wf hW ha).2.1
      nlinarith
    · exact B_le hIC ha ha' hg

theorem V_lip (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) {a a' : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (ha' : a' ∈ Set.Icc (0:ℝ) 1) (h : a' ≤ a) :
    M.util (a, b) (a, b) ≤ M.util (a', b) (a', b) + (a - a') := by
  rcases hg : M.good (a, b) with _ | g
  · rw [uN hg]; have := V_nonneg hIR ha' (b := b) (M := M); linarith
  · cases g
    · have := sub_A hIC ha ha' hg
      have := (wf hW ha).2.2
      have := (wf hW ha).2.1
      nlinarith
    · have := B_le hIC ha ha' hg; linarith

theorem takesA (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (h : M.util (0, b) (0, b) < M.util (a, b) (a, b)) : M.good (a, b) = some Good.A := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  rcases hg : M.good (a, b) with _ | g
  · rw [uN hg] at h; have := V_nonneg hIR h0 (b := b) (M := M); linarith
  · cases g
    · rfl
    · have := B_le hIC ha h0 hg; linarith

theorem V_le_self (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hA : M.good (a, b) = some Good.A) : M.util (a, b) (a, b) ≤ a := by
  rw [uA hA]
  obtain ⟨h1, h2, h3⟩ := wf hW ha
  simp only
  nlinarith [ha.1]

theorem U_le_b (hb : 0 < b) (hb1 : b ≤ 1) (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) :
    M.util (0, b) (0, b) ≤ b := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  obtain ⟨h1, h2, h3⟩ := wf hW h0 (b := b) (M := M)
  rcases hg : M.good ((0:ℝ), b) with _ | g
  · rw [uN hg]; linarith
  · cases g
    · rw [uA hg]; simp only; nlinarith
    · rw [uB hg]; simp only; nlinarith

end

/-- the cutoff `â` -/
noncomputable def ahat (M : Mechanism) (b : ℝ) : ℝ :=
  sInf ({a | a ∈ Set.Icc (0:ℝ) 1 ∧ M.util (0, b) (0, b) < M.util (a, b) (a, b)} ∪ {1})

section
variable {b : ℝ} {M : Mechanism}

theorem ahat_bdd : BddBelow ({a | a ∈ Set.Icc (0:ℝ) 1 ∧ M.util (0, b) (0, b) < M.util (a, b) (a, b)} ∪ {1}) :=
  ⟨0, by
    rintro x (⟨hx, _⟩ | hx)
    · exact hx.1
    · rw [Set.mem_singleton_iff.1 hx]; exact zero_le_one⟩

theorem ahat_ne : ({a | a ∈ Set.Icc (0:ℝ) 1 ∧ M.util (0, b) (0, b) < M.util (a, b) (a, b)} ∪ {1}).Nonempty :=
  ⟨1, Or.inr rfl⟩

theorem ahat_le_one : ahat M b ≤ 1 := csInf_le ahat_bdd (Or.inr rfl)

theorem ahat_nonneg : 0 ≤ ahat M b := le_csInf ahat_ne (by
    rintro x (⟨hx, _⟩ | hx)
    · exact hx.1
    · rw [Set.mem_singleton_iff.1 hx]; exact zero_le_one)

theorem H1 (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (h : ahat M b < a) : M.util (0, b) (0, b) < M.util (a, b) (a, b) := by
  obtain ⟨s, hs, hsa⟩ := exists_lt_of_csInf_lt ahat_ne h
  rcases hs with ⟨hs1, hs2⟩ | hs
  · exact lt_of_lt_of_le hs2 (V_mono hW hIC hIR hs1 ha hsa.le)
  · rw [Set.mem_singleton_iff.1 hs] at hsa; exact absurd ha.2 (not_le.2 hsa)

theorem H2 {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (h : a < ahat M b) :
    M.util (a, b) (a, b) ≤ M.util (0, b) (0, b) := by
  by_contra hc
  exact absurd (csInf_le ahat_bdd (Or.inl ⟨ha, not_le.1 hc⟩)) (not_le.2 h)

theorem H4 (hb : 0 < b) (hb1 : b ≤ 1) (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) :
    M.util (0, b) (0, b) ≤ ahat M b := by
  apply le_csInf ahat_ne
  rintro x (⟨hx, hx2⟩ | hx)
  · have := V_le_self hW hx (takesA hIC hIR hx hx2); linarith
  · rw [Set.mem_singleton_iff.1 hx]; linarith [U_le_b hb hb1 hW]

theorem V_ge (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    M.util (0, b) (0, b) ≤ M.util (a, b) (a, b) :=
  V_mono hW hIC hIR ⟨le_refl _, zero_le_one⟩ ha ha.1

theorem H3 (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    M.util (a, b) (a, b) ≤ M.util (0, b) (0, b) + max (a - ahat M b) 0 := by
  rcases lt_or_ge a (ahat M b) with h | h
  · have := H2 ha h (M := M); have := le_max_right (a - ahat M b) 0; linarith
  · have hm := le_max_left (a - ahat M b) 0
    suffices hs : M.util (a, b) (a, b) ≤ M.util (0, b) (0, b) + (a - ahat M b) by linarith
    apply le_of_forall_pos_le_add
    intro ε hε
    have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
    rcases lt_or_ge (ahat M b - ε) 0 with h1 | h1
    · have := V_lip hW hIC hIR ha h0 ha.1 (M := M); linarith
    · have ha' : ahat M b - ε ∈ Set.Icc (0:ℝ) 1 := ⟨h1, by linarith [ahat_le_one (M := M) (b := b)]⟩
      have := V_lip hW hIC hIR ha ha' (by linarith) (M := M)
      have := H2 ha' (by linarith) (M := M)
      linarith

theorem flat (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (h : a < ahat M b) (hA : M.good (a, b) = some Good.A) : M.qual (a, b) = 0 := by
  have ha' : (a + ahat M b) / 2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [ha.1, ahat_nonneg (M := M) (b := b)], by linarith [ahat_le_one (M := M) (b := b), ha.2]⟩
  have h1 := sub_A hIC ha ha' hA
  have h2 := H2 (M := M) (b := b) ha' (by linarith)
  have h3 := V_ge hW hIC hIR ha
  have h4 := (wf hW ha).2.1
  have : M.qual (a, b) * ((a + ahat M b) / 2 - a) ≤ 0 := by linarith
  have hp : 0 < (a + ahat M b) / 2 - a := by linarith
  have : M.qual (a, b) ≤ 0 := by
    by_contra hc; push_neg at hc; nlinarith
  linarith

end

/-- the toll mechanism with cutoff `t` and B free: A at toll `t - b`, B at toll `0`. -/
noncomputable def NM (b t : ℝ) : Mechanism where
  toll q := if t < q.1 then t - b else 0
  qual _ := 1
  good q := if t < q.1 then some Good.A else some Good.B

theorem NM_util (b t : ℝ) (p q : ℝ × ℝ) :
    (NM b t).util p q = if t < q.1 then p.1 - (t - b) else p.2 := by
  by_cases h : t < q.1 <;> simp [Mechanism.util, NM, h, Mechanism.value]

theorem NM_paid (b t : ℝ) (q : ℝ × ℝ) : (NM b t).paid q = if t < q.1 then t - b else 0 := by
  by_cases h : t < q.1 <;> simp [Mechanism.paid, NM, h]


theorem EM_eq (M : Mechanism) (q : ℝ × ℝ) :
    M.util q q + M.paid q = if M.good q = some Good.A then M.qual q * q.1
      else if M.good q = some Good.B then M.qual q * q.2 else 0 := by
  rw [util_eq, paid_eq]; split_ifs <;> ring

section
variable {b : ℝ} {M : Mechanism}

/-- pointwise utility domination -/
theorem dom_u (hb : 0 < b) (hb1 : b ≤ 1) (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    M.util (a, b) (a, b) ≤ (NM b (max (ahat M b) b)).util (a, b) (a, b) := by
  rw [NM_util]
  have h3 := H3 hW hIC hIR ha
  have h4 := H4 hb hb1 hW hIC hIR
  have h5 := U_le_b hb hb1 hW
  have m1 := le_max_left (ahat M b) b
  have m2 := le_max_right (ahat M b) b
  simp only
  rcases le_total (a - ahat M b) 0 with h | h
  · rw [max_eq_right h] at h3
    split_ifs <;> linarith
  · rw [max_eq_left h] at h3
    rcases le_total (ahat M b) b with h' | h'
    · rw [max_eq_right h']; split_ifs <;> linarith
    · rw [max_eq_left h']; split_ifs <;> linarith

/-- pointwise surplus domination, off `a = â` -/
theorem dom_E (hb : 0 < b) (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hne : a ≠ ahat M b) :
    M.util (a, b) (a, b) + M.paid (a, b) ≤
      (NM b (max (ahat M b) b)).util (a, b) (a, b) + (NM b (max (ahat M b) b)).paid (a, b) := by
  rw [EM_eq, NM_util, NM_paid]
  have hw := wf hW ha
  have m1 := le_max_left (ahat M b) b
  have m2 := le_max_right (ahat M b) b
  simp only
  rcases hg : M.good (a, b) with _ | g
  · simp only [reduceCtorEq, if_false]; split_ifs <;> linarith [ha.1]
  · cases g
    · simp only [if_true]
      have hqa : M.qual (a, b) * a ≤ a := by nlinarith [ha.1]
      split_ifs with ht
      · linarith
      · rcases le_or_gt a b with hab | hab
        · linarith
        · have hlt : a < ahat M b := by
            rcases lt_or_gt_of_ne hne with h | h
            · exact h
            · exfalso; apply ht; rcases le_total (ahat M b) b with h' | h'
              · rw [max_eq_right h']; exact hab
              · rw [max_eq_left h']; exact h
          have := flat hW hIC hIR ha hlt hg
          rw [this]; linarith
    · rw [if_neg (by simp), if_pos rfl]
      have : M.qual (a, b) * b ≤ b := by nlinarith
      split_ifs <;> linarith

/-- strict utility domination for damaged participants -/
theorem sdom_u (hb : 0 < b) (hb1 : b ≤ 1) (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hne : a ≠ ahat M b) (ha0 : 0 < a)
    (hp : M.good (a, b) ≠ none) (hq : M.qual (a, b) ≠ 1) :
    M.util (a, b) (a, b) < (NM b (max (ahat M b) b)).util (a, b) (a, b) := by
  have hw := wf hW ha
  have hq1 : M.qual (a, b) < 1 := lt_of_le_of_ne hw.2.2 hq
  have m1 := le_max_left (ahat M b) b
  have m2 := le_max_right (ahat M b) b
  rcases hg : M.good (a, b) with _ | g
  · exact absurd hg hp
  · cases g
    · rw [uA hg]
      simp only
      by_cases ht : max (ahat M b) b < a
      · -- subgradient at the midpoint
        set t := max (ahat M b) b with ht_def
        have ha' : (a + t) / 2 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ha.2]⟩
        have h1 := sub_A hIC ha ha' hg
        have h2 := dom_u hb hb1 hW hIC hIR ha' (M := M)
        rw [NM_util] at h2 ⊢
        simp only [← ht_def] at h2 ⊢
        rw [if_pos (by linarith : t < (a + t) / 2)] at h2
        rw [if_pos ht]
        rw [uA hg] at h1
        simp only at h1
        have : (1 - M.qual (a, b)) * ((a - t) / 2) > 0 := mul_pos (by linarith) (by linarith)
        nlinarith
      · rw [NM_util]; simp only; rw [if_neg ht]
        rcases le_or_gt a b with hab | hab
        · nlinarith
        · have hlt : a < ahat M b := by
            rcases lt_or_gt_of_ne hne with h | h
            · exact h
            · exfalso; apply ht; rcases le_total (ahat M b) b with h' | h'
              · rw [max_eq_right h']; exact hab
              · rw [max_eq_left h']; exact h
          have := flat hW hIC hIR ha hlt hg
          rw [this]; linarith
    · rw [uB hg, NM_util]
      simp only
      have : M.qual (a, b) * b < b := by nlinarith
      split_ifs with ht <;> linarith

/-- strict surplus domination for damaged participants -/
theorem sdom_E (hb : 0 < b) (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    (hIC : M.IsIC (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hne : a ≠ ahat M b) (ha0 : 0 < a)
    (hp : M.good (a, b) ≠ none) (hq : M.qual (a, b) ≠ 1) :
    M.util (a, b) (a, b) + M.paid (a, b) <
      (NM b (max (ahat M b) b)).util (a, b) (a, b) + (NM b (max (ahat M b) b)).paid (a, b) := by
  rw [EM_eq, NM_util, NM_paid]
  have hw := wf hW ha
  have hq1 : M.qual (a, b) < 1 := lt_of_le_of_ne hw.2.2 hq
  have m1 := le_max_left (ahat M b) b
  have m2 := le_max_right (ahat M b) b
  simp only
  rcases hg : M.good (a, b) with _ | g
  · exact absurd hg hp
  · cases g
    · simp only [if_true]
      have hqa : M.qual (a, b) * a < a := by nlinarith
      split_ifs with ht
      · linarith
      · rcases le_or_gt a b with hab | hab
        · linarith
        · have hlt : a < ahat M b := by
            rcases lt_or_gt_of_ne hne with h | h
            · exact h
            · exfalso; apply ht; rcases le_total (ahat M b) b with h' | h'
              · rw [max_eq_right h']; exact hab
              · rw [max_eq_left h']; exact h
          have := flat hW hIC hIR ha hlt hg
          rw [this]; linarith
    · rw [if_neg (by simp), if_pos rfl]
      have : M.qual (a, b) * b < b := by nlinarith
      split_ifs <;> linarith

end


theorem memT' {b : ℝ} {q : ℝ × ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)) :
    q = (q.1, b) ∧ q.1 ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨x, y⟩ := q
  simp only [Set.mem_prod, Set.mem_singleton_iff] at hq
  obtain ⟨h1, rfl⟩ := hq
  exact ⟨rfl, h1⟩

theorem NM_feasible {μ : Measure (ℝ × ℝ)} {b sA sB : ℝ} {M : Mechanism} (hμ : IsProbabilityMeasure μ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hsB : 1 ≤ sB)
    (hM : M.Feasible (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)) μ sA sB) :
    (NM b (max (ahat M b) b)).Feasible (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)) μ sA sB := by
  obtain ⟨hW, hIC, hIR, hmA, _⟩ := hM
  set t := max (ahat M b) b with ht_def
  have m2 : b ≤ t := le_max_right _ _
  have hsetA : {q : ℝ × ℝ | (NM b t).good q = some Good.A} = {q | t < q.1} := by
    ext q; by_cases h : t < q.1 <;> simp [NM, h]
  have hsetB : {q : ℝ × ℝ | (NM b t).good q = some Good.B} = {q | t < q.1}ᶜ := by
    ext q; by_cases h : t < q.1 <;> simp [NM, h] <;> linarith
  have hmeas : MeasurableSet {q : ℝ × ℝ | t < q.1} := measurableSet_lt measurable_const measurable_fst
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro q _
    refine ⟨?_, zero_le_one, le_refl _⟩
    show 0 ≤ (if t < q.1 then t - b else 0)
    split_ifs <;> linarith
  · exact Measurable.ite hmeas measurable_const measurable_const
  · exact measurable_const
  · rw [hsetA]; exact hmeas
  · rw [hsetB]; exact hmeas.compl
  · intro p hp q hq
    obtain ⟨hp1, hp2⟩ := memT' hp
    rw [NM_util, NM_util, hp1]
    simp only
    split_ifs <;> linarith
  · intro p hp
    obtain ⟨hp1, hp2⟩ := memT' hp
    rw [NM_util, hp1]; simp only
    split_ifs with h <;> linarith
  · refine le_trans (measure_mono ?_) hmA
    rintro q ⟨hq, hg⟩
    refine ⟨hq, ?_⟩
    obtain ⟨hq1, hq2⟩ := memT' hq
    have ht : t < q.1 := by
      by_contra h; simp [NM, h] at hg
    have := H1 hW hIC hIR hq2 (lt_of_le_of_lt (le_max_left _ _) ht)
    rw [hq1]
    exact takesA hIC hIR hq2 this
  · calc Mechanism.allocMass μ _ (NM b t) Good.B ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal sB := by rw [ENNReal.one_le_ofReal]; exact hsB

theorem bounds {b : ℝ} {M : Mechanism} (hb1 : b ≤ 1) (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) {q : ℝ × ℝ}
    (hq : q ∈ Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)) :
    0 ≤ M.util q q ∧ M.util q q ≤ 1 ∧ 0 ≤ M.paid q ∧ M.paid q ≤ 1 := by
  have hu := hIR q hq
  have hw := hW.1 q hq
  obtain ⟨hq1, hq2⟩ := memT' hq
  have e1 := util_eq M q q
  have e2 := paid_eq M q
  have hb' : q.2 = b := by rw [hq1]
  refine ⟨hu, ?_, ?_, ?_⟩ <;>
  · split_ifs at e1 e2 <;> nlinarith [hq2.1, hq2.2]

theorem integ {μ : Measure (ℝ × ℝ)} {b γ : ℝ} {M : Mechanism}
    (hμ : IsTypeDist (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)) μ) (hb1 : b ≤ 1) (hγ : γ ∈ Set.Icc (0:ℝ) 1)
    (hW : M.WellFormed (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)))
    (hIR : M.IsIR (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ))) :
    Integrable (fun q => M.util q q + γ * M.paid q) μ := by
  haveI := hμ.1
  have hmeas : Measurable (fun q => M.util q q + γ * M.paid q) := by
    have e : (fun q => M.util q q + γ * M.paid q) = fun q =>
        (if M.good q = some Good.A then M.qual q * q.1 - M.toll q
          else if M.good q = some Good.B then M.qual q * q.2 - M.toll q else 0) +
        γ * (if M.good q = some Good.A then M.toll q
          else if M.good q = some Good.B then M.toll q else 0) := by
      funext q; rw [util_eq, paid_eq]
    rw [e]
    obtain ⟨_, ht, hqm, hA, hB⟩ := hW
    refine Measurable.add (Measurable.ite hA ((hqm.mul measurable_fst).sub ht)
      (Measurable.ite hB ((hqm.mul measurable_snd).sub ht) measurable_const))
      (measurable_const.mul (Measurable.ite hA ht (Measurable.ite hB ht measurable_const)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 2 ?_
  have hae := measure_eq_zero_iff_ae_notMem.mp hμ.2.1
  filter_upwards [hae] with q hq
  have hq' : q ∈ Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ) := by
    simp only [Set.mem_compl_iff, not_not] at hq; exact hq
  obtain ⟨h1, h2, h3, h4⟩ := bounds hb1 hW hIR hq'
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [hγ.1, hγ.2]

end ScreeningTollsDamages.P1Aux

open ScreeningTollsDamages ScreeningTollsDamages.Mechanism MeasureTheory ScreeningTollsDamages.P1Aux

theorem solution (μ : Measure (ℝ × ℝ)) (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    (hμ : IsTypeDist (Set.Icc 0 1 ×ˢ {b}) μ) (sA sB : ℝ) (hsA : 0 < sA) (hsA1 : sA < 1)
    (hsB : 1 ≤ sB) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (∀ M : Mechanism, IsOptimalIn (fun _ => True) (Set.Icc 0 1 ×ˢ {b}) μ sA sB (fun _ => 1) γ M →
      μ {q | q ∈ Set.Icc 0 1 ×ˢ {b} ∧ M.good q ≠ none ∧ M.qual q ≠ 1} = 0) ∧
    ∀ M : Mechanism, M.Feasible (Set.Icc 0 1 ×ˢ {b}) μ sA sB →
      ∃ M' : Mechanism, M'.Feasible (Set.Icc 0 1 ×ˢ {b}) μ sA sB ∧
        (∀ q ∈ Set.Icc 0 1 ×ˢ {b}, M'.qual q = 1) ∧
        (∀ q ∈ Set.Icc 0 1 ×ˢ {b}, M.util q q ≤ M'.util q q) ∧
        wObjective μ (fun _ => 1) γ M ≤ wObjective μ (fun _ => 1) γ M' := by
  haveI : NullSingletonClass μ := hμ.2.2
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  have hTae := measure_eq_zero_iff_ae_notMem.mp hμ.2.1
  have phi_le : ∀ M : Mechanism, M.Feasible (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)) μ sA sB →
      ∀ q ∈ Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ), q.1 ≠ ahat M b →
      M.util q q + γ * M.paid q ≤
        (NM b (max (ahat M b) b)).util q q + γ * (NM b (max (ahat M b) b)).paid q := by
    intro M hM q hq hne
    obtain ⟨hW, hIC, hIR, _, _⟩ := hM
    obtain ⟨hq1, hq2⟩ := memT' hq
    have hu := dom_u hb hb1 hW hIC hIR hq2 (M := M)
    have hE := dom_E hb hW hIC hIR hq2 hne
    rw [← hq1] at hu hE
    nlinarith [mul_nonneg (sub_nonneg.2 hγ1) (sub_nonneg.2 hu), mul_nonneg hγ0 (sub_nonneg.2 hE)]
  have phi_lt : ∀ M : Mechanism, M.Feasible (Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ)) μ sA sB →
      ∀ q ∈ Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ), q.1 ≠ ahat M b → q.1 ≠ 0 →
      M.good q ≠ none → M.qual q ≠ 1 →
      M.util q q + γ * M.paid q <
        (NM b (max (ahat M b) b)).util q q + γ * (NM b (max (ahat M b) b)).paid q := by
    intro M hM q hq hne hne0 hp hqq
    obtain ⟨hW, hIC, hIR, _, _⟩ := hM
    obtain ⟨hq1, hq2⟩ := memT' hq
    have ha0 : 0 < q.1 := lt_of_le_of_ne hq2.1 (Ne.symm hne0)
    have hp' : M.good (q.1, b) ≠ none := by rwa [← hq1]
    have hqq' : M.qual (q.1, b) ≠ 1 := by rwa [← hq1]
    have hu := sdom_u hb hb1 hW hIC hIR hq2 hne ha0 hp' hqq'
    have hE := sdom_E hb hW hIC hIR hq2 hne ha0 hp' hqq'
    rw [← hq1] at hu hE
    set du := (NM b (max (ahat M b) b)).util q q - M.util q q with hdu
    set dE := (NM b (max (ahat M b) b)).util q q + (NM b (max (ahat M b) b)).paid q -
      (M.util q q + M.paid q) with hdE
    have hdu0 : 0 < du := by rw [hdu]; linarith
    have hdE0 : 0 < dE := by rw [hdE]; linarith
    have hm0 : 0 < min du dE := lt_min hdu0 hdE0
    have k1 : (1 - γ) * min du dE ≤ (1 - γ) * du :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have k2 : γ * min du dE ≤ γ * dE := mul_le_mul_of_nonneg_left (min_le_right _ _) hγ0
    have : (1 - γ) * du + γ * dE > 0 := by nlinarith
    rw [hdu, hdE] at this
    nlinarith
  refine ⟨?_, ?_⟩
  · intro M hopt
    obtain ⟨_, hM, hmax⟩ := hopt
    have hN := NM_feasible hμ.1 hb hb1 hsB hM
    have h1 := hmax _ trivial hN
    simp only [wObjective, one_mul] at h1
    have iM := integ hμ hb1 hγ hM.1 hM.2.2.1
    have iN := integ hμ hb1 hγ hN.1 hN.2.2.1
    have hint := iN.sub iM
    have hnonneg : 0 ≤ᵐ[μ] ((fun q => (NM b (max (ahat M b) b)).util q q +
        γ * (NM b (max (ahat M b) b)).paid q) - fun q => M.util q q + γ * M.paid q) := by
      filter_upwards [hTae, Measure.ae_ne μ (ahat M b, b)] with q hq hne
      have hq' : q ∈ Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ) := by
        simp only [Set.mem_compl_iff, not_not] at hq; exact hq
      have hne' : q.1 ≠ ahat M b := by
        intro h; apply hne; rw [(memT' hq').1, h]
      have := phi_le M hM q hq' hne'
      simp only [Pi.zero_apply, Pi.sub_apply]; linarith
    have hzero : ∫ q, ((fun q => (NM b (max (ahat M b) b)).util q q +
        γ * (NM b (max (ahat M b) b)).paid q) - fun q => M.util q q + γ * M.paid q) q ∂μ = 0 := by
      have e := integral_sub iN iM
      have g := integral_nonneg_of_ae hnonneg
      simp only [Pi.sub_apply] at e g ⊢
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1 hzero
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae, hTae, Measure.ae_ne μ (ahat M b, b), Measure.ae_ne μ (0, b)] with
      q hf hq hne1 hne2
    rintro ⟨hqT, hp, hqq⟩
    have hq1 := (memT' hqT).1
    have hne1' : q.1 ≠ ahat M b := by intro h; apply hne1; rw [hq1, h]
    have hne2' : q.1 ≠ 0 := by intro h; apply hne2; rw [hq1, h]
    have := phi_lt M hM q hqT hne1' hne2' hp hqq
    simp only [Pi.zero_apply, Pi.sub_apply] at hf
    linarith
  · intro M hM
    have hN := NM_feasible hμ.1 hb hb1 hsB hM
    refine ⟨NM b (max (ahat M b) b), hN, fun q _ => rfl, ?_, ?_⟩
    · intro q hq
      obtain ⟨hq1, hq2⟩ := memT' hq
      have := dom_u hb hb1 hM.1 hM.2.1 hM.2.2.1 hq2 (M := M)
      rwa [← hq1] at this
    · simp only [wObjective, one_mul]
      apply integral_mono_ae (integ hμ hb1 hγ hM.1 hM.2.2.1) (integ hμ hb1 hγ hN.1 hN.2.2.1)
      filter_upwards [hTae, Measure.ae_ne μ (ahat M b, b)] with q hq hne
      have hq' : q ∈ Set.Icc (0:ℝ) 1 ×ˢ ({b} : Set ℝ) := by
        simp only [Set.mem_compl_iff, not_not] at hq; exact hq
      have hne' : q.1 ≠ ahat M b := by
        intro h; apply hne; rw [(memT' hq').1, h]
      exact phi_le M hM q hq' hne'
