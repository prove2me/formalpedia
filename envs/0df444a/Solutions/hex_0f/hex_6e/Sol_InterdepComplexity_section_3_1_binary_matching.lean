-- Prove2me | solution 1 for InterdepComplexity.section_3_1_binary_matching
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:46:31.173518+00:00
-- url     : https://prove2.me/submissions/ed4788f9-4da1-4447-81f2-98c537e7f258

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios

namespace InterdepComplexity.S31
open InterdepComplexity

variable {n : ℕ}

theorem others_join (i : Fin n) (t : Fin 2) (r : Others n 2 i) : others (join i t r) i = r := by
  funext j; simp [others, join, j.2]

theorem join_at (i : Fin n) (t : Fin 2) (r : Others n 2 i) : join i t r i = t := by simp [join]

theorem join_self (s : Profile n 2) (i : Fin n) : join i (s i) (others s i) = s := by
  funext j; by_cases h : j = i
  · subst h; simp [join]
  · simp [join, others, h]

theorem rev_of_ne {t t' : Fin 2} (h : t ≠ t') : t' = Fin.rev t := by
  revert t t'; decide

/-- the neighbour of `s` across coordinate `i` -/
def nb (s : Profile n 2) (i : Fin n) : Profile n 2 := join i (s i).rev (others s i)

theorem nb_at (s : Profile n 2) (i : Fin n) : nb s i i = (s i).rev := join_at _ _ _
theorem others_nb (s : Profile n 2) (i : Fin n) : others (nb s i) i = others s i := others_join _ _ _
theorem nb_nb (s : Profile n 2) (i : Fin n) : nb (nb s i) i = s := by
  show join i (nb s i i).rev (others (nb s i) i) = s
  rw [nb_at, others_nb, Fin.rev_rev, join_self]

/-- deterministic rule: unique selected agent -/
theorem det_sel {n k : ℕ} {x : AllocRule n k} (hnn : ∀ i s, 0 ≤ x i s) (hsum : ∀ s, ∑ i, x i s = 1)
    (hdet : IsDeterministic x) (s : Profile n k) :
    ∃ i, x i s = 1 ∧ ∀ j, j ≠ i → x j s = 0 := by
  classical
  have : ∃ i, x i s = 1 := by
    by_contra h
    push Not at h
    have h0 : ∀ j, x j s = 0 := fun j => (hdet j s).resolve_right (h j)
    have := hsum s
    simp [h0] at this
  obtain ⟨i, hi⟩ := this
  refine ⟨i, hi, fun j hj => ?_⟩
  rcases hdet j s with h | h
  · exact h
  · exfalso
    have hle := Finset.add_le_sum (f := fun j => x j s) (fun l _ => hnn l s)
      (Finset.mem_univ j) (Finset.mem_univ i) hj
    rw [hsum s, h, hi] at hle
    norm_num at hle

theorem sum_sel {n k : ℕ} {x : AllocRule n k} (ρ : Fin n → Profile n k → ℝ) (s : Profile n k) (i : Fin n)
    (hi : x i s = 1) (hz : ∀ j, j ≠ i → x j s = 0) : ∑ j, x j s * ρ j s = ρ i s := by
  classical
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, zero_mul])
    (fun h => absurd (Finset.mem_univ i) h), hi, one_mul]

theorem main (ρ : Fin n → Profile n 2 → ℝ) (hρ : ∀ i s, 0 < ρ i s)
    (σ : SignalOrders n 2) (hirr : ∀ i r t, ¬ σ i r t t)
    (hasym : ∀ i r t t', σ i r t t' → ¬ σ i r t' t) (γ : ℝ) (hγ : 0 < γ) :
    let A : Profile n 2 → Fin n → Prop := fun s i => 1 / γ ≤ ρ i s
    let Cn : Profile n 2 → Fin n → Prop := fun s i => ∃ t, σ i (others s i) (s i) t
    let must : Profile n 2 → Prop := fun s => ∀ i, A s i → Cn s i
    let nb : Profile n 2 → Fin n → Profile n 2 := fun s i => join i (s i).rev (others s i)
    let edge : Profile n 2 → Fin n → Prop := fun s i =>
      σ i (others s i) (s i) (s i).rev ∧ A s i ∧ A (nb s i) i ∧ must s
    ((∃ x ∈ detTruthful σ, ratioD ρ x ≤ γ) ↔
      ∃ μ : Profile n 2 → Fin n, (∀ s, must s → edge s (μ s)) ∧
        ∀ s s', must s → must s' → nb s (μ s) = nb s' (μ s') → s = s') := by
  classical
  intro A Cn must nb' edge
  have hnb : ∀ s i, nb' s i = nb s i := fun _ _ => rfl
  -- a selected agent with 1/ρ ≤ γ is acceptable
  have hA : ∀ s i, 1 / ρ i s ≤ γ → A s i := by
    intro s i h
    show 1 / γ ≤ ρ i s
    rw [div_le_iff₀ hγ]; rw [div_le_iff₀ (hρ i s)] at h; linarith
  have hA' : ∀ s i, A s i → 1 / ρ i s ≤ γ := by
    intro s i h
    have h' : 1 / γ ≤ ρ i s := h
    rw [div_le_iff₀ (hρ i s)]; rw [div_le_iff₀ hγ] at h'; linarith
  constructor
  · rintro ⟨x, ⟨⟨hnn, hsum, hmon⟩, hdet⟩, hr⟩
    choose sel hsel hz using det_sel hnn hsum hdet
    have hAsel : ∀ s, A s (sel s) := by
      intro s
      apply hA
      have : 1 / ∑ j, x j s * ρ j s ≤ ratioD ρ x := by
        unfold ratioD ratioV
        exact le_ciSup (f := fun s => 1 / ∑ j, x j s * ρ j s) (Set.finite_range _).bddAbove s
      rw [sum_sel ρ s (sel s) (hsel s) (hz s)] at this
      linarith
    -- selection propagates along σ
    have hprop : ∀ s i, sel s = i → σ i (others s i) (s i) (s i).rev → sel (nb s i) = i := by
      intro s i hi hσ
      subst hi
      have h1 := hmon (sel s) (others s (sel s)) (s (sel s)) (s (sel s)).rev hσ
      rw [join_self, hsel s] at h1
      have h2 : x (sel s) (nb s (sel s)) = 1 := by
        rcases hdet (sel s) (nb s (sel s)) with h | h
        · exfalso; unfold nb at h; rw [h] at h1; norm_num at h1
        · exact h
      by_contra hne
      rw [hz _ _ (fun h => hne h.symm)] at h2
      norm_num at h2
    refine ⟨sel, fun s hs => ?_, fun s s' hs hs' he => ?_⟩
    · obtain ⟨t, ht⟩ := hs (sel s) (hAsel s)
      have htr : t = (s (sel s)).rev := rev_of_ne (fun h => hirr _ _ _ (h ▸ ht))
      subst htr
      refine ⟨ht, hAsel s, ?_, hs⟩
      have := hprop s (sel s) rfl ht
      have h := hAsel (nb s (sel s)); rw [this] at h; rw [hnb]; exact h
    · obtain ⟨t, ht⟩ := hs (sel s) (hAsel s)
      have htr : t = (s (sel s)).rev := rev_of_ne (fun h => hirr _ _ _ (h ▸ ht))
      subst htr
      obtain ⟨t', ht'⟩ := hs' (sel s') (hAsel s')
      have htr' : t' = (s' (sel s')).rev := rev_of_ne (fun h => hirr _ _ _ (h ▸ ht'))
      subst htr'
      have e1 := hprop s _ rfl ht
      have e2 := hprop s' _ rfl ht'
      rw [hnb, hnb] at he
      have hij : sel s = sel s' := by rw [← e1, ← e2, he]
      rw [← nb_nb s (sel s), ← nb_nb s' (sel s'), ← hij, he, hij]
  · rintro ⟨μ, hμ, hinj⟩
    -- may-match vertices have an acceptable unconstrained agent
    have hfree : ∀ s, ¬ must s → ∃ i, A s i ∧ ¬ Cn s i := by
      intro s hs; by_contra h; push Not at h; exact hs h
    -- targets are not must-match
    have htgt : ∀ s, must s → ¬ must (nb s (μ s)) := by
      intro s hs hm
      obtain ⟨hσ, -, hA2, -⟩ := hμ s hs
      obtain ⟨t, ht⟩ := hm (μ s) hA2
      have hrev : nb s (μ s) (μ s) = (s (μ s)).rev := nb_at _ _
      rw [others_nb, hrev] at ht
      have htr : t = (s (μ s)) := by
        have := rev_of_ne (t := (s (μ s)).rev) (t' := t)
          (fun (h : (s (μ s)).rev = t) => hirr _ _ _ (by rw [h] at ht; exact ht))
        rw [this, Fin.rev_rev]
      subst htr
      exact hasym _ _ _ _ hσ ht
    let sel : Profile n 2 → Fin n := fun s =>
      if hs : must s then μ s
      else if h : ∃ s0, must s0 ∧ nb s0 (μ s0) = s then μ h.choose
      else (hfree s hs).choose
    have hsel_must : ∀ s, must s → sel s = μ s := fun s hs => by simp [sel, hs]
    have hsel_tgt : ∀ s0, must s0 → sel (nb s0 (μ s0)) = μ s0 := by
      intro s0 h0
      have hnm := htgt s0 h0
      have hex : ∃ s1, must s1 ∧ nb s1 (μ s1) = nb s0 (μ s0) := ⟨s0, h0, rfl⟩
      simp only [sel, hnm, dite_false, hex, dite_true]
      have := hex.choose_spec
      rw [hinj _ _ this.1 h0 this.2]
    have hsel_free : ∀ s, ¬ must s → (¬ ∃ s0, must s0 ∧ nb s0 (μ s0) = s) →
        A s (sel s) ∧ ¬ Cn s (sel s) := by
      intro s hs hn
      simp only [sel, hs, dite_false, hn]
      exact (hfree s hs).choose_spec
    have hAsel : ∀ s, A s (sel s) := by
      intro s
      by_cases hs : must s
      · rw [hsel_must s hs]; exact (hμ s hs).2.1
      · by_cases hn : ∃ s0, must s0 ∧ nb s0 (μ s0) = s
        · obtain ⟨s0, h0, rfl⟩ := hn
          rw [hsel_tgt s0 h0]; exact (hμ s0 h0).2.2.1
        · exact (hsel_free s hs hn).1
    let x : AllocRule n 2 := fun i s => if i = sel s then 1 else 0
    have hxs : ∀ s, ∑ j, x j s * ρ j s = ρ (sel s) s :=
      fun s => sum_sel ρ s (sel s) (by simp [x]) (fun j hj => by simp [x, hj])
    refine ⟨x, ⟨⟨fun i s => by simp only [x]; split_ifs <;> norm_num, fun s => by simp [x], ?_⟩,
      fun i s => by simp only [x]; split_ifs <;> simp⟩, ?_⟩
    · -- monotonicity
      intro i r t t' hσ
      have htt : t' = t.rev := rev_of_ne (fun h => hirr _ _ _ (h ▸ hσ))
      subst htt
      set s := join i t r with hsdef
      have hsi : s i = t := join_at _ _ _
      have hso : others s i = r := others_join _ _ _
      have hs' : join i t.rev r = nb s i := by unfold nb; rw [hsi, hso]
      rw [hs']
      by_cases hx : i = sel s
      · -- selected at s: show selected at nb s i
        have hσs : σ i (others s i) (s i) (s i).rev := by rw [hsi, hso]; exact hσ
        have : sel (nb s i) = i := by
          by_cases hs : must s
          · have hμi : μ s = i := by rw [← hsel_must s hs, hx]
            rw [← hμi]; exact hsel_tgt s hs
          · by_cases hn : ∃ s0, must s0 ∧ nb s0 (μ s0) = s
            · exfalso
              obtain ⟨s0, h0, hs0⟩ := hn
              have hμi : μ s0 = i := by rw [← hsel_tgt s0 h0, hs0, hx]
              obtain ⟨hσ0, -⟩ := hμ s0 h0
              rw [hμi] at hσ0
              have e : s0 = nb s i := by rw [← hs0, hμi, nb_nb]
              subst e
              rw [nb_at, others_nb, Fin.rev_rev] at hσ0
              exact hasym _ _ _ _ hσs hσ0
            · exact absurd ⟨_, hσs⟩ (hx ▸ (hsel_free s hs hn).2)
        simp only [x, this, if_true]; split_ifs <;> norm_num
      · simp only [x, if_neg hx]; split_ifs <;> norm_num
    · -- ratio
      unfold ratioD ratioV
      have : Nonempty (Profile n 2) := ⟨fun _ => 0⟩
      refine ciSup_le fun s => ?_
      rw [hxs]; exact hA' _ _ (hAsel s)

end InterdepComplexity.S31

open InterdepComplexity in
theorem solution {n : ℕ} (ρ : Fin n → Profile n 2 → ℝ)
    (hρ : ∀ i s, 0 < ρ i s) (σ : SignalOrders n 2) (hirr : ∀ i r t, ¬ σ i r t t)
    (hasym : ∀ i r t t', σ i r t t' → ¬ σ i r t' t) (γ : ℝ) (hγ : 0 < γ) :
    let A : Profile n 2 → Fin n → Prop := fun s i => 1 / γ ≤ ρ i s
    let Cn : Profile n 2 → Fin n → Prop := fun s i => ∃ t, σ i (others s i) (s i) t
    let must : Profile n 2 → Prop := fun s => ∀ i, A s i → Cn s i
    let nb : Profile n 2 → Fin n → Profile n 2 := fun s i => join i (s i).rev (others s i)
    let edge : Profile n 2 → Fin n → Prop := fun s i =>
      σ i (others s i) (s i) (s i).rev ∧ A s i ∧ A (nb s i) i ∧ must s
    ((∃ x ∈ detTruthful σ, ratioD ρ x ≤ γ) ↔
      ∃ μ : Profile n 2 → Fin n, (∀ s, must s → edge s (μ s)) ∧
        ∀ s s', must s → must s' → nb s (μ s) = nb s' (μ s') → s = s') :=
  InterdepComplexity.S31.main ρ hρ σ hirr hasym γ hγ
