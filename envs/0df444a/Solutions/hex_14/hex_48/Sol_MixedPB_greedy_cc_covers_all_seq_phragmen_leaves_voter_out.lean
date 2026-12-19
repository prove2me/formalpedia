-- Prove2me | solution 1 for MixedPB.greedy_cc_covers_all_seq_phragmen_leaves_voter_out
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:32:48.749546+00:00
-- url     : https://prove2.me/submissions/9bed539b-a3a9-4a37-aaf0-b69f3301fc49

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

set_option autoImplicit false

namespace MixedPB
namespace GCCvsPhrag

/-- Voters 0, 1 approve projects 0 and 1 (cost 1 each); voter 2 approves project 2
(cost 11/10); budget 21/10. -/
noncomputable def inst : Instance 3 (Fin 3) where
  budget := 21 / 10
  approvals := ![{0, 1}, {0, 1}, {2}]
  cost := ![1, 1, 11 / 10]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma bud : inst.budget = 21 / 10 := rfl
lemma appr : inst.approvals = ![{0, 1}, {0, 1}, {2}] := rfl
lemma c0 : inst.cost 0 = 1 := rfl
lemma c1 : inst.cost 1 = 1 := rfl
lemma c2 : inst.cost 2 = 11 / 10 := rfl

lemma sup0 : supporters inst 0 = {0, 1} := by simp only [supporters, appr]; decide
lemma sup1 : supporters inst 1 = {0, 1} := by simp only [supporters, appr]; decide
lemma sup2 : supporters inst 2 = {2} := by simp only [supporters, appr]; decide

lemma cs (S : Finset (Fin 3)) : costSet inst S =
    (if (0 : Fin 3) ∈ S then 1 else 0) + (if (1 : Fin 3) ∈ S then 1 else 0) +
      (if (2 : Fin 3) ∈ S then 11 / 10 else 0) := by
  unfold costSet
  have h : S = Finset.univ.filter (· ∈ S) := by ext; simp
  conv_lhs => rw [h]
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [c0, c1, c2]

lemma aff_iff (S : Finset (Fin 3)) (q : Fin 3) :
    AffordableAt inst inst.budget S q ↔ q ∉ S ∧ costSet inst S + inst.cost q ≤ 21 / 10 :=
  Iff.rfl

def Good (S : Finset (Fin 3)) : Prop :=
  S = ∅ ∨ S = {0} ∨ S = {1} ∨ ∀ i, (inst.approvals i ∩ S).Nonempty

lemma score_def (S : Finset (Fin 3)) (q : Fin 3) :
    greedyCCScore inst S q =
      ((supporters inst q).filter fun i => inst.approvals i ∩ S = ∅).card / inst.cost q := rfl

lemma cc_inv {S T : Finset (Fin 3)} (h : GreedyCCRun inst inst.budget S T) :
    Good S → ∀ i, (inst.approvals i ∩ T).Nonempty := by
  induction h with
  | stop S hstop =>
    intro hg
    rcases hstop with hex | hall
    · rcases hg with rfl | rfl | rfl | hall
      · have := hex 2 (by simp); rw [cs, c2, bud] at this; simp at this; norm_num at this
      · have := hex 2 (by simp); rw [cs, c2, bud] at this; simp at this; norm_num at this
      · have := hex 2 (by simp); rw [cs, c2, bud] at this; simp at this; norm_num at this
      · exact hall
    · exact hall
  | step S T p hunrep haff hmax _ ih =>
    intro hg
    apply ih
    obtain ⟨u, hu⟩ := hunrep
    rcases hg with rfl | rfl | rfl | hall
    · have h2 := hmax 0 ⟨by simp, by rw [cs, c0, bud]; norm_num⟩
      rw [score_def, score_def] at h2
      fin_cases p
      · right; left; rfl
      · right; right; left; rfl
      · exfalso
        have e0 : ((supporters inst 0).filter fun i => inst.approvals i ∩ ∅ = ∅).card = 2 := by
          simp only [supporters, appr]; decide
        have e2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ ∅ = ∅).card = 1 := by
          simp only [supporters, appr]; decide
        simp only [Fin.reduceFinMk] at h2
        rw [e0, e2, c0, c2] at h2; norm_num at h2
    · have h2 := hmax 2 ⟨by decide, by rw [cs, c2, bud]; simp; norm_num⟩
      rw [score_def, score_def] at h2
      fin_cases p
      · exact absurd haff.1 (by simp)
      · exfalso
        have e1 : ((supporters inst 1).filter fun i => inst.approvals i ∩ {0} = ∅).card = 0 := by
          simp only [supporters, appr]; decide
        have e2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ {0} = ∅).card = 1 := by
          simp only [supporters, appr]; decide
        simp only [Fin.reduceFinMk] at h2
        rw [e1, e2, c1, c2] at h2; norm_num at h2
      · right; right; right
        intro i; fin_cases i <;> simp only [appr] <;> decide
    · have h2 := hmax 2 ⟨by decide, by rw [cs, c2, bud]; simp; norm_num⟩
      rw [score_def, score_def] at h2
      fin_cases p
      · exfalso
        have e1 : ((supporters inst 0).filter fun i => inst.approvals i ∩ {1} = ∅).card = 0 := by
          simp only [supporters, appr]; decide
        have e2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ {1} = ∅).card = 1 := by
          simp only [supporters, appr]; decide
        simp only [Fin.reduceFinMk] at h2
        rw [e1, e2, c0, c2] at h2; norm_num at h2
      · exact absurd haff.1 (by simp)
      · right; right; right
        intro i; fin_cases i <;> simp only [appr] <;> decide
    · exact absurd (hall u) (by simp [hu])

lemma supp01 (q : Fin 3) (hq : q ≠ 2) : supporters inst q = {0, 1} := by
  fin_cases q
  · exact sup0
  · exact sup1
  · exact absurd rfl hq

lemma earned (ℓ : Fin 3 → ℝ) (q : Fin 3) (hq : q ≠ 2) (t : ℝ) :
    phragmenEarned inst ℓ q t = max 0 (t - ℓ 0) + max 0 (t - ℓ 1) := by
  unfold phragmenEarned; rw [supp01 q hq]; simp

lemma earned2 (ℓ : Fin 3 → ℝ) (t : ℝ) : phragmenEarned inst ℓ 2 t = max 0 (t - ℓ 2) := by
  unfold phragmenEarned; rw [sup2]; simp

lemma cost01 (q : Fin 3) (hq : q ≠ 2) : inst.cost q = 1 := by
  fin_cases q
  · rfl
  · rfl
  · exact absurd rfl hq

noncomputable def L : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

lemma upd_L (p : Fin 3) (hp : p ≠ 2) : phragmenUpdate inst (fun _ => 0) p (1 / 2) = L := by
  funext i
  simp only [phragmenUpdate, supp01 p hp]
  fin_cases i <;> simp [L]

/-- The other cheap project. -/
def other (p : Fin 3) : Fin 3 := if p = 0 then 1 else 0

lemma other_ne (p : Fin 3) (hp : p ≠ 2) : other p ≠ p ∧ other p ≠ 2 := by
  fin_cases p <;> simp_all [other]

lemma pair (p : Fin 3) (hp : p ≠ 2) : insert (other p) ({p} : Finset (Fin 3)) = {0, 1} := by
  fin_cases p
  · decide
  · decide
  · exact absurd rfl hp

lemma final {ℓ ℓf : Fin 3 → ℝ} {S T : Finset (Fin 3)} (hS : S = {0, 1})
    (h : SeqPhragmenRun inst inst.budget ℓ S ℓf T) : T = {0, 1} := by
  cases h with
  | stop => exact hS
  | step _ _ _ _ q _ haff =>
    exfalso
    subst hS
    obtain ⟨hq, hc⟩ := haff
    have hq2 : q = 2 := by fin_cases q <;> simp_all
    subst hq2; rw [cs, c2, bud] at hc; simp at hc; norm_num at hc

lemma second {p : Fin 3} (hp : p ≠ 2) {ℓf : Fin 3 → ℝ} {T : Finset (Fin 3)}
    (h : SeqPhragmenRun inst inst.budget L {p} ℓf T) : T = {0, 1} := by
  obtain ⟨ho1, ho2⟩ := other_ne p hp
  have haffo : AffordableAt inst inst.budget {p} (other p) := by
    refine ⟨by simpa using ho1, ?_⟩
    rw [cs, cost01 _ ho2, bud]
    fin_cases p <;> simp_all [other] <;> norm_num
  cases h with
  | stop _ _ hstop =>
    exfalso
    rcases hstop with hex | hnone
    · have := hex (other p) haffo.1; linarith [haffo.2]
    · have := hnone (other p) haffo; rw [supp01 _ ho2] at this; simp at this
  | step _ _ _ _ q t haff ht hmin hrest =>
    by_cases hq2 : q = 2
    · exfalso
      subst hq2
      rw [earned2, c2] at ht
      have htv : t = 11 / 10 := by
        simp only [L] at ht
        rcases le_total 0 (t - ![1 / 2, 1 / 2, (0 : ℝ)] 2) with h | h
        · rw [max_eq_right h] at ht; simp at ht; linarith
        · rw [max_eq_left h] at ht; norm_num at ht
      have := hmin (other p) haffo 1 (by rw [htv]; norm_num)
      rw [earned _ _ ho2, cost01 _ ho2] at this
      simp [L] at this; norm_num at this
    · have hqo : q = other p := by
        have := haff.1
        fin_cases p <;> fin_cases q <;> simp_all [other]
      subst hqo
      exact final (pair p hp) hrest

lemma first {ℓf : Fin 3 → ℝ} {T : Finset (Fin 3)}
    (h : SeqPhragmenRun inst inst.budget (fun _ => 0) ∅ ℓf T) : T = {0, 1} := by
  have haff0 : AffordableAt inst inst.budget ∅ 0 := ⟨by simp, by rw [cs, c0, bud]; norm_num⟩
  cases h with
  | stop _ _ hstop =>
    exfalso
    rcases hstop with hex | hnone
    · have := hex 0 (by simp); linarith [haff0.2]
    · have := hnone 0 haff0; rw [sup0] at this; simp at this
  | step _ _ _ _ p t haff ht hmin hrest =>
    by_cases hp2 : p = 2
    · exfalso
      subst hp2
      rw [earned2, c2] at ht
      have htv : t = 11 / 10 := by
        rcases le_total 0 (t - 0) with h | h
        · rw [max_eq_right h] at ht; linarith
        · rw [max_eq_left h] at ht; norm_num at ht
      have := hmin 0 haff0 (1 / 2) (by rw [htv]; norm_num)
      rw [earned _ _ (by decide), c0] at this; norm_num at this
    · rw [earned _ _ hp2, cost01 _ hp2] at ht
      have htv : t = 1 / 2 := by
        rcases le_total 0 t with h | h
        · simp only [sub_zero, max_eq_right h] at ht; linarith
        · simp only [sub_zero, max_eq_left h] at ht; norm_num at ht
      subst htv
      rw [upd_L p hp2] at hrest
      exact second hp2 (by simpa using hrest)

lemma run_exists : ∃ ℓf, SeqPhragmenRun inst inst.budget (fun _ => 0) ∅ ℓf {0, 1} := by
  have hstop : SeqPhragmenRun inst inst.budget (phragmenUpdate inst L 1 1) {1, 0}
      (phragmenUpdate inst L 1 1) {1, 0} := by
    refine SeqPhragmenRun.stop _ _ (Or.inl ?_)
    intro q hq
    have hq2 : q = 2 := by fin_cases q <;> simp_all
    subst hq2; rw [cs, c2, bud]; simp; norm_num
  have h2 : SeqPhragmenRun inst inst.budget L {0} (phragmenUpdate inst L 1 1) {1, 0} := by
    refine SeqPhragmenRun.step _ {0} _ _ 1 1 ⟨by decide, by rw [cs, c1, bud]; simp; norm_num⟩
      ?_ ?_ (by simpa using hstop)
    · rw [earned _ _ (by decide), c1]
      have e0 : L 0 = 1 / 2 := rfl
      have e1 : L 1 = 1 / 2 := rfl
      rw [e0, e1, max_eq_right (by norm_num)]; norm_num
    · intro q hq u hu
      by_cases hq2 : q = 2
      · subst hq2; rw [earned2, c2]
        have : L 2 = 0 := rfl
        rw [this, sub_zero]
        exact max_lt (by norm_num) (by linarith)
      · have hq1 : q = 1 := by
          have := hq.1; fin_cases q <;> simp_all
        subst hq1; rw [earned _ _ (by decide), c1]
        have e0 : L 0 = 1 / 2 := rfl
        have e1 : L 1 = 1 / 2 := rfl
        rw [e0, e1]
        have hm : max 0 (u - 1 / 2) < 1 / 2 := max_lt (by norm_num) (by linarith)
        linarith
  have e : ({1, 0} : Finset (Fin 3)) = {0, 1} := by decide
  refine ⟨phragmenUpdate inst L 1 1, ?_⟩
  rw [← e]
  refine SeqPhragmenRun.step _ ∅ _ _ 0 (1 / 2) ⟨by simp, by rw [cs, c0, bud]; norm_num⟩
    ?_ ?_ ?_
  · rw [earned _ _ (by decide), c0]; norm_num
  · intro q _ u hu
    by_cases hq2 : q = 2
    · subst hq2; rw [earned2, c2]
      rcases le_total 0 (u - 0) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; norm_num
    · rw [earned _ _ hq2, cost01 _ hq2]
      rcases le_total 0 u with h | h
      · simp only [sub_zero, max_eq_right h]; linarith
      · simp only [sub_zero, max_eq_left h]; norm_num
  · rw [upd_L 0 (by decide)]
    simpa using h2

end GCCvsPhrag
end MixedPB

open MixedPB MixedPB.GCCvsPhrag in
theorem solution :
    ∃ (I : Instance 3 (Fin 3)),
      (∃ T, GreedyCCRun I I.budget ∅ T) ∧
      (∀ T, GreedyCCRun I I.budget ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) ∧
      (∃ ℓf T, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf T) ∧
      (∀ ℓf T, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf T → I.approvals 2 ∩ T = ∅) := by
  refine ⟨inst, ?_, fun T h => cc_inv h (Or.inl rfl), ?_, ?_⟩
  · have hall : ∀ i, (inst.approvals i ∩ insert 2 (insert 0 ∅)).Nonempty := by
      intro i; fin_cases i <;> simp only [appr] <;> decide
    refine ⟨_, GreedyCCRun.step ∅ _ 0 ⟨0, by simp⟩ ⟨by simp, by rw [cs, c0, bud]; norm_num⟩ ?_
      (GreedyCCRun.step _ _ 2 ⟨2, by simp only [appr]; decide⟩
        ⟨by decide, by rw [cs, c2, bud]; simp; norm_num⟩ ?_ (GreedyCCRun.stop _ (Or.inr hall)))⟩
    · intro q _
      rw [score_def, score_def]
      have e0 : ((supporters inst 0).filter fun i => inst.approvals i ∩ ∅ = ∅).card = 2 := by
        simp only [supporters, appr]; decide
      rw [e0, c0]
      by_cases hq2 : q = 2
      · subst hq2
        have e2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ ∅ = ∅).card = 1 := by
          simp only [supporters, appr]; decide
        rw [e2, c2]; norm_num
      · rw [cost01 q hq2]
        have : ((supporters inst q).filter fun i => inst.approvals i ∩ ∅ = ∅).card ≤ 2 := by
          calc _ ≤ (supporters inst q).card := Finset.card_filter_le _ _
            _ = 2 := by rw [supp01 q hq2]; decide
        have : (((supporters inst q).filter fun i => inst.approvals i ∩ ∅ = ∅).card : ℝ) ≤ 2 := by
          exact_mod_cast this
        simpa using this
    · intro q hq
      rw [score_def, score_def]
      have e2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ insert 0 ∅ = ∅).card = 1 := by
        simp only [supporters, appr]; decide
      rw [e2, c2]
      have hq1 : q = 1 ∨ q = 2 := by have := hq.1; fin_cases q <;> simp_all
      rcases hq1 with rfl | rfl
      · have e1 : ((supporters inst 1).filter fun i => inst.approvals i ∩ insert 0 ∅ = ∅).card = 0 := by
          simp only [supporters, appr]; decide
        rw [e1, c1]; norm_num
      · rw [e2, c2]
  · obtain ⟨ℓf, h⟩ := run_exists; exact ⟨ℓf, _, h⟩
  · intro ℓf T h
    rw [first h, appr]; decide
