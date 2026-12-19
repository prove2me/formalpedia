-- Prove2me | solution 1 for MixedPB.mes_selects_all_of_rich_voters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:52:55.280727+00:00
-- url     : https://prove2.me/submissions/2f2a3a17-11d8-4136-9461-a460563b42b7

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (P₀ : Finset P)
    (b : Fin n → ℝ) (hb : ∀ i, costSet I Finset.univ ≤ b i) (Pstar : Finset P)
    (h : IsMESOutcome I μ P₀ b Pstar) : Pstar = Finset.univ := by
  classical
  have hcnn : ∀ S : Finset P, 0 ≤ costSet I S := fun S =>
    Finset.sum_nonneg fun p _ => (I.cost_pos p).le
  -- invariant: every voter keeps at least the cost of the unchosen projects
  have inv : ∀ s t : MESState n P, MESRun I μ s t →
      (∀ i, costSet I (Finset.univ \ s.chosen) ≤ s.remaining i) →
      (∀ i, costSet I (Finset.univ \ t.chosen) ≤ t.remaining i) := by
    intro s t hrun
    induction hrun with
    | refl s => exact id
    | step s t u p ρ hsel ht _ ih =>
      intro hs
      apply ih
      subst ht
      obtain ⟨⟨hpnot, _⟩, ⟨⟨hρ, hsum⟩, _⟩, _⟩ := hsel
      have hsplit : costSet I (Finset.univ \ s.chosen) =
          I.cost p + costSet I (Finset.univ \ insert p s.chosen) := by
        have : Finset.univ \ s.chosen = insert p (Finset.univ \ insert p s.chosen) := by
          ext q; by_cases hq : q = p <;> simp [hq, hpnot]
        rw [this, costSet, Finset.sum_insert (by simp)]; rfl
      have hrnn : ∀ j, 0 ≤ s.remaining j := fun j => (hcnn _).trans (hs j)
      have hterm_nn : ∀ j, 0 ≤ min (s.remaining j) (ρ * μ p) := fun j =>
        le_min (hrnn j) (mul_nonneg hρ (hμ p).le)
      intro i
      simp only [mesNext]
      split_ifs with hi
      · have hle : min (s.remaining i) (ρ * μ p) ≤ I.cost p := by
          rw [← hsum]
          exact Finset.single_le_sum (f := fun j => min (s.remaining j) (ρ * μ p))
            (fun j _ => hterm_nn j) hi
        have := hs i
        linarith
      · have := hs i
        have := (I.cost_pos p).le
        linarith
  obtain ⟨s, hrun, hterm, rfl⟩ := h
  have hinit : ∀ i, costSet I (Finset.univ \ P₀) ≤ b i := by
    intro i
    refine le_trans ?_ (hb i)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
      (fun p _ _ => (I.cost_pos p).le)
  have hs := inv _ _ hrun hinit
  by_contra hne
  obtain ⟨p, hp⟩ : ∃ p, p ∉ s.chosen := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  have hlt := hterm p hp
  obtain ⟨j, hj⟩ : (supporters I p).Nonempty := by
    simpa [supporters] using I.support_nonempty p
  have hrnn : ∀ k, 0 ≤ s.remaining k := fun k => (hcnn _).trans (hs k)
  have h1 : s.remaining j ≤ SupporterFunds I s p :=
    Finset.single_le_sum (f := s.remaining) (fun k _ => hrnn k) hj
  have h2 : I.cost p ≤ costSet I (Finset.univ \ s.chosen) :=
    Finset.single_le_sum (f := I.cost) (fun q _ => (I.cost_pos q).le) (by simp [hp])
  linarith [hs j]
