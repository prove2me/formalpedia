-- Prove2me | solution 1 for FoundationsRL.TabularRL.lemma16_optimism
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T05:16:00.756483+00:00
-- url     : https://prove2.me/submissions/80b9d61c-c22f-4268-959d-9ab9fe79ea86

import Mathlib
import Definitions.hex_fc.hex_ef.Def_FoundationsRL_RLBasics_Core
import Definitions.hex_b7.hex_ef.Def_FoundationsRL_TabularRL_optQ

open FoundationsRL.RLBasics FoundationsRL.TabularRL

section aux
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] {H : ℕ}

private theorem Vdecomp (M : EpisodicMDP S A H) (π : Policy S A H) (h : ℕ) (s : S) (hh : h < H) :
    V M π h s = ∑ a, π h s a * Q M π h s a := by
  unfold V Q
  have e1 : H - h = (H - h - 1) + 1 := by omega
  rw [e1, valueAux]
  have hl : H - 1 - (H - h - 1) = h := by omega
  simp only [hl]
  apply Finset.sum_congr rfl
  intro a _
  rw [if_pos hh]
  have e2 : ∀ s', V M π (h+1) s' = valueAux M π (H - h - 1) s' := by
    intro s'; unfold V; rw [Nat.sub_sub]
  simp only [e2]

private theorem valueAux_le (M : EpisodicMDP S A H)
    (hR : ∀ h, h < H → ∀ s a, 0 ≤ M.R h s a ∧ M.R h s a ≤ 1)
    (π : Policy S A H) (hπ : IsPolicy H π) :
    ∀ k, k ≤ H → ∀ s, valueAux M π k s ≤ k := by
  intro k
  induction k with
  | zero => intro _ s; simp [valueAux]
  | succ k ih =>
    intro hk s
    have hlt : H - 1 - k < H := by omega
    obtain ⟨hpn, hps⟩ := hπ (H - 1 - k) hlt s
    simp only [valueAux]
    have : ∀ a, π (H - 1 - k) s a * (M.R (H - 1 - k) s a +
        ∑ s', M.P (H - 1 - k) s a s' * valueAux M π k s') ≤ π (H - 1 - k) s a * ((k:ℝ) + 1) := by
      intro a
      apply mul_le_mul_of_nonneg_left _ (hpn a)
      have h1 : ∑ s', M.P (H - 1 - k) s a s' * valueAux M π k s' ≤ ∑ s', M.P (H - 1 - k) s a s' * (k:ℝ) :=
        Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (ih (by omega) s') (M.P_nonneg _ _ _ _))
      rw [← Finset.sum_mul, M.P_sum_one, one_mul] at h1
      linarith [(hR _ hlt s a).2]
    calc _ ≤ ∑ a, π (H - 1 - k) s a * ((k:ℝ) + 1) := Finset.sum_le_sum (fun a _ => this a)
      _ = (k:ℝ) + 1 := by rw [← Finset.sum_mul, hps, one_mul]
      _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring

private theorem Q_bdd (M : EpisodicMDP S A H)
    (hR : ∀ h, h < H → ∀ s a, 0 ≤ M.R h s a ∧ M.R h s a ≤ 1) (h : ℕ) (s : S) (a : A) :
    BddAbove (Set.range fun π : {π : Policy S A H // IsPolicy H π} => Q M π.1 h s a) := by
  refine ⟨(H:ℝ) + 1, ?_⟩
  rintro _ ⟨π, rfl⟩
  unfold Q
  split_ifs with hh
  · have h1 : ∑ s', M.P h s a s' * V M π.1 (h+1) s' ≤ ∑ s', M.P h s a s' * (H:ℝ) := by
      apply Finset.sum_le_sum
      intro s' _
      apply mul_le_mul_of_nonneg_left _ (M.P_nonneg _ _ _ _)
      have := valueAux_le M hR π.1 π.2 (H - (h+1)) (by omega) s'
      have h2 : ((H - (h+1) : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le _ _
      exact le_trans this h2
    rw [← Finset.sum_mul, M.P_sum_one, one_mul] at h1
    linarith [(hR h hh s a).2]
  · positivity

end aux

theorem solution {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S]
    [DecidableEq A] {H : ℕ} (M : EpisodicMDP S A H)
    (hR : ∀ h, h < H → ∀ s a, 0 ≤ M.R h s a ∧ M.R h s a ≤ 1)
    (hV : ∀ h, h < H → ∀ s, 0 ≤ Vstar M h s ∧ Vstar M h s ≤ 1)
    (Phat : ℕ → S → A → S → ℝ) (hPhat_nonneg : ∀ h, h < H → ∀ s a s', 0 ≤ Phat h s a s')
    (hPhat_sum : ∀ h, h < H → ∀ s a, ∑ s' : S, Phat h s a s' = 1)
    (b : ℕ → S → A → ℝ)
    (hb : ∀ h, h < H → ∀ s a,
      |∑ s' : S, Phat h s a s' * Vstar M (h + 1) s' - ∑ s' : S, M.P h s a s' * Vstar M (h + 1) s'|
        ≤ b h s a) :
    ∀ h, h < H →
      (∀ s a, Qstar M h s a ≤ optQ H M.R Phat b h s a) ∧
      (∀ s, Vstar M h s ≤ ⨆ a : A, optQ H M.R Phat b h s a) := by
  have hunf : ∀ h s a, optQ H M.R Phat b h s a = if h < H then
      min 1 (M.R h s a + ∑ s', Phat h s a s' * (⨆ a', optQ H M.R Phat b (h + 1) s' a')
        + b h s a) else 0 := by
    intro h s a; rw [optQ]
  -- a policy exists
  have hne : Nonempty {π : Policy S A H // IsPolicy H π} := by
    refine ⟨⟨fun _ _ _ => 1 / (Fintype.card A : ℝ), ?_⟩⟩
    intro h _ s
    refine ⟨fun a => by positivity, ?_⟩
    simp [Finset.sum_const, Finset.card_univ]
  have hQle : ∀ h s a (π : {π : Policy S A H // IsPolicy H π}), Q M π.1 h s a ≤ Qstar M h s a :=
    fun h s a π => le_ciSup (Q_bdd M hR h s a) π
  have hQV : ∀ h s a, Qstar M h s a ≤ Vstar M h s := fun h s a =>
    le_ciSup (Finite.bddAbove_range _) a
  have hQstarH : ∀ s a, Qstar M H s a = 0 := by
    intro s a
    unfold Qstar Q
    simp
  have hVstarH : ∀ s, Vstar M H s = 0 := by
    intro s
    unfold Vstar
    simp [hQstarH]
  have hVπle : ∀ (π : {π : Policy S A H // IsPolicy H π}) h, h ≤ H → ∀ s,
      V M π.1 h s ≤ Vstar M h s := by
    intro π h hh s
    rcases Nat.lt_or_ge h H with hlt | hge
    · rw [Vdecomp M π.1 h s hlt]
      obtain ⟨hpn, hps⟩ := π.2 h hlt s
      calc ∑ a, π.1 h s a * Q M π.1 h s a ≤ ∑ a, π.1 h s a * Vstar M h s := by
            apply Finset.sum_le_sum
            intro a _
            exact mul_le_mul_of_nonneg_left (le_trans (hQle h s a π) (hQV h s a)) (hpn a)
        _ = Vstar M h s := by rw [← Finset.sum_mul, hps, one_mul]
    · have : h = H := le_antisymm hh hge
      subst this
      rw [hVstarH]
      unfold V
      simp [valueAux]
  -- main induction (downward)
  have key : ∀ d, ∀ h, h + d = H → ∀ s a, Qstar M h s a ≤ optQ H M.R Phat b h s a := by
    intro d
    induction d with
    | zero =>
      intro h hh s a
      have : h = H := by omega
      subst this
      rw [hQstarH, hunf, if_neg (lt_irrefl _)]
    | succ d ih =>
      intro h hh s a
      have hlt : h < H := by omega
      have IH := ih (h+1) (by omega)
      have hVle : ∀ s', Vstar M (h+1) s' ≤ ⨆ a', optQ H M.R Phat b (h+1) s' a' := by
        intro s'
        exact ciSup_mono (Finite.bddAbove_range _) (fun a' => IH s' a')
      rw [hunf, if_pos hlt]
      have := hne
      apply ciSup_le
      intro π
      apply le_min
      · exact le_trans (hQle h s a π) (le_trans (hQV h s a) (hV h hlt s).2)
      · unfold Q
        rw [if_pos hlt]
        have h1 : ∑ s', M.P h s a s' * V M π.1 (h+1) s' ≤ ∑ s', M.P h s a s' * Vstar M (h+1) s' :=
          Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left
            (hVπle π (h+1) (by omega) s') (M.P_nonneg _ _ _ _))
        have h2 : ∑ s', Phat h s a s' * Vstar M (h+1) s' ≤
            ∑ s', Phat h s a s' * (⨆ a', optQ H M.R Phat b (h + 1) s' a') :=
          Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (hVle s')
            (hPhat_nonneg h hlt s a s'))
        have h3 := hb h hlt s a
        have h4 := le_trans (le_abs_self _) (le_trans (le_refl _) h3)
        have h5 := (abs_le.mp h3).1
        linarith
  intro h hh
  have hd : ∃ d, h + d = H := ⟨H - h, by omega⟩
  obtain ⟨d, hd⟩ := hd
  refine ⟨key d h hd, fun s => ?_⟩
  exact ciSup_mono (Finite.bddAbove_range _) (fun a => key d h hd s a)
