-- Prove2me | solution 1 for MixedPB.bos_two_voters_individual_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:27:28.190497+00:00
-- url     : https://prove2.me/submissions/a568e2a4-4e47-4736-8849-2206c7dfe333

import Theorems.hex_c9.hex_fb.Thm_MixedPB_bos_run_properties
import Theorems.hex_97.hex_51.Thm_MixedPB_bos_voter_spending_le_cost_satisfaction
set_option autoImplicit false
open MixedPB

namespace BOSTwoAux
variable {P : Type*} [Fintype P] [DecidableEq P]

lemma costSet_mono (I : Instance 2 P) {S T : Finset P} (h : S ⊆ T) :
    costSet I S ≤ costSet I T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun q _ _ => (I.cost_pos q).le

/-- Cost split: approved by `i` / not approved by `i`. -/
lemma cost_split (I : Instance 2 P) (i : Fin 2) (S : Finset P) :
    costSet I S = costSet I (S ∩ I.approvals i) + costSet I (S.filter fun q => q ∉ I.approvals i) := by
  unfold costSet
  rw [← Finset.sum_filter_add_sum_filter_not S (fun q => q ∈ I.approvals i),
    Finset.filter_mem_eq_inter]

lemma supp_other (I : Instance 2 P) (i j : Fin 2) (hall : ∀ k : Fin 2, k = i ∨ k = j)
    (q : P) (hq : q ∉ I.approvals i) : supporters I q = {j} := by
  obtain ⟨k, hk⟩ := I.support_nonempty q
  ext l
  unfold supporters
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hl
    rcases hall l with rfl | rfl
    · exact absurd hl hq
    · rfl
  · rintro rfl
    have hk' : q ∈ I.approvals k := (Finset.mem_filter.mp hk).2
    rcases hall k with rfl | rfl
    · exact absurd hk' hq
    · exact hk'

/-- While voter `i` can still pay `c(p)` alone, `p` has a BOS certificate of ratio at most `1`. -/
lemma good_certificate (I : Instance 2 P) (i j : Fin 2) (hij : i ≠ j)
    (hall : ∀ k : Fin 2, k = i ∨ k = j) (b : Fin 2 → ℝ) (hbj : 0 ≤ b j) (p : P)
    (hp : p ∈ I.approvals i) (hbi : I.cost p ≤ b i) :
    ∃ α ρ, BOSAffordable I b p α ρ ∧ ρ / α ≤ 1 := by
  have hc := I.cost_pos p
  have hi : i ∈ supporters I p := by
    unfold supporters; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  by_cases hj : j ∈ supporters I p
  · have hsupp : supporters I p = {i, j} := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro _; exact hall k
      · rintro (rfl | rfl)
        · exact hi
        · exact hj
    set x := max (I.cost p / 2) (I.cost p - b j) with hx
    have hxc : x ≤ I.cost p := max_le (by linarith) (by linarith)
    refine ⟨1, x / I.cost p, ⟨one_pos, le_rfl, div_nonneg (le_trans (by positivity)
      (le_max_left _ _)) hc.le, ?_⟩, ?_⟩
    · have hxx : 1 * (x / I.cost p) * I.cost p = x := by
        rw [one_mul, div_mul_cancel₀ _ hc.ne']
      rw [hsupp, Finset.sum_pair hij, hxx, one_mul, min_eq_right (le_trans hxc hbi)]
      by_cases hb2 : I.cost p / 2 ≤ b j
      · have hxe : x = I.cost p / 2 := max_eq_left (by linarith)
        rw [hxe, min_eq_right hb2]; ring
      · push_neg at hb2
        have hxe : x = I.cost p - b j := max_eq_right (by linarith)
        rw [hxe, min_eq_left (by linarith)]; ring
    · rw [div_one, div_le_one hc]; exact hxc
  · have hsupp : supporters I p = {i} := by
      ext k
      simp only [Finset.mem_singleton]
      constructor
      · intro hk
        rcases hall k with rfl | rfl
        · rfl
        · exact absurd hk hj
      · rintro rfl; exact hi
    refine ⟨1, 1, ⟨one_pos, le_rfl, zero_le_one, ?_⟩, by norm_num⟩
    rw [hsupp, Finset.sum_singleton, one_mul, one_mul, one_mul, min_eq_right hbi]

/-- A project approved only by `j` and selected with ratio at most `1` is paid in full by `j`. -/
lemma other_step (I : Instance 2 P) (i j : Fin 2) (hall : ∀ k : Fin 2, k = i ∨ k = j)
    (b : Fin 2 → ℝ) (q : P) (hq : q ∉ I.approvals i) (α ρ : ℝ)
    (hbos : BOSAffordable I b q α ρ) (hr : ρ / α ≤ 1) :
    I.cost q ≤ b j ∧ bosUpdate I b q ρ j = b j - I.cost q := by
  obtain ⟨hα0, hα1, hρ, heq⟩ := hbos
  have hc := I.cost_pos q
  rw [supp_other I i j hall q hq, Finset.sum_singleton] at heq
  have hρα : ρ ≤ α := by rwa [div_le_one hα0] at hr
  rcases le_total (b j) (α * ρ * I.cost q) with h | h
  · rw [min_eq_left h] at heq
    -- `b j = α c ≤ α ρ c ≤ α² c`, forcing `α = 1 = ρ`
    have h1 : α * I.cost q ≤ α * ρ * I.cost q := by linarith
    have hρ1 : 1 ≤ ρ := by
      by_contra hlt; push_neg at hlt
      have : α * ρ * I.cost q < α * 1 * I.cost q := by
        apply mul_lt_mul_of_pos_right _ hc
        exact mul_lt_mul_of_pos_left hlt hα0
      linarith
    have hα : α = 1 := le_antisymm hα1 (le_trans hρ1 hρα)
    have hρ' : ρ = 1 := le_antisymm (hα ▸ hρα) hρ1
    subst hα; subst hρ'
    refine ⟨by linarith, ?_⟩
    unfold bosUpdate
    rw [supp_other I i j hall q hq, if_pos (Finset.mem_singleton_self _), max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h] at heq
    have hρ' : ρ = 1 := by
      have : α * I.cost q * (ρ - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 (mul_pos hα0 hc).ne'
      · linarith
    have hα : α = 1 := le_antisymm hα1 (hρ' ▸ hρα)
    subst hα; subst hρ'
    refine ⟨by linarith, ?_⟩
    unfold bosUpdate
    rw [supp_other I i j hall q hq, if_pos (Finset.mem_singleton_self _), max_eq_right (by linarith)]
    ring

lemma update_nonneg (I : Instance 2 P) (b : Fin 2 → ℝ) (hb : ∀ k, 0 ≤ b k) (q : P) (ρ : ℝ)
    (k : Fin 2) : 0 ≤ bosUpdate I b q ρ k := by
  unfold bosUpdate; split_ifs
  · exact le_max_left _ _
  · exact hb k

lemma update_le (I : Instance 2 P) (b : Fin 2 → ℝ) (q : P) (ρ : ℝ) (hρ : 0 ≤ ρ) (hb : ∀ k, 0 ≤ b k)
    (k : Fin 2) : bosUpdate I b q ρ k ≤ b k := by
  unfold bosUpdate; split_ifs
  · exact max_le (hb k) (by nlinarith [(I.cost_pos q).le])
  · exact le_rfl

lemma key (I : Instance 2 P) (i j : Fin 2) (hij : i ≠ j) (hall : ∀ k : Fin 2, k = i ∨ k = j)
    (p : P) (hp : p ∈ I.approvals i) (B : ℝ)
    (b : Fin 2 → ℝ) (S : Finset P) (bf : Fin 2 → ℝ) (T : Finset P) (h : BOSRun I B b S bf T) :
    (∀ k, 0 ≤ b k) → AffordableAt I B S p → I.cost p ≤ bf i →
      costSet I (S.filter fun q => q ∉ I.approvals i) ≤ B / 2 - b j →
      costSatisfaction I i T + I.cost p ≤ B / 2 → p ∉ T → False := by
  induction h with
  | stop b S hstop =>
    intro hb hpaff hbi _ _ _
    rcases hstop with hex | hnone
    · have := hex p hpaff.1; linarith [hpaff.2]
    · have := hnone p hpaff i (by unfold supporters; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      linarith [I.cost_pos p]
    | step b S bf T q α ρ haffq hbos hmin hrest ih =>
    intro hb hpaff hbi hcost hviol hpT
    have hb' := update_nonneg I b hb q ρ
    obtain ⟨hsubT, -, hbf, -⟩ := bos_run_properties I B _ bf _ T hrest hb'
    have hbi' : I.cost p ≤ b i :=
      le_trans hbi (le_trans (hbf i).2 (update_le I b q ρ hbos.2.2.1 hb i))
    obtain ⟨α', ρ', hcert, hr'⟩ := good_certificate I i j hij hall b (hb j) p hp hbi'
    have hratio : ρ / α ≤ 1 := le_trans (hmin p α' ρ' hpaff hcert) hr'
    have hqp : q ≠ p := by
      rintro rfl; exact hpT (hsubT (Finset.mem_insert_self _ _))
    -- the cost of projects not approved by `i` stays covered by `j`'s spending
    have hcost' : costSet I ((insert q S).filter fun q => q ∉ I.approvals i)
        ≤ B / 2 - bosUpdate I b q ρ j := by
      by_cases hqi : q ∈ I.approvals i
      · rw [Finset.filter_insert, if_neg (not_not.mpr hqi)]
        linarith [update_le I b q ρ hbos.2.2.1 hb j]
      · obtain ⟨_, hupd⟩ := other_step I i j hall b q hqi α ρ hbos hratio
        rw [Finset.filter_insert, if_pos hqi]
        unfold costSet at hcost ⊢
        rw [Finset.sum_insert (fun h => haffq.1 (Finset.mem_filter.mp h).1), hupd]
        linarith
    have hpS' : p ∉ insert q S := by
      rw [Finset.mem_insert, not_or]; exact ⟨fun h => hqp h.symm, hpaff.1⟩
    by_cases hp' : costSet I (insert q S) + I.cost p ≤ B
    · exact ih hb' ⟨hpS', hp'⟩ hbi hcost' hviol hpT
    · push_neg at hp'
      have hA : costSet I (insert q S ∩ I.approvals i) ≤ costSatisfaction I i T :=
        costSet_mono I (Finset.inter_subset_inter_right hsubT)
      rw [cost_split I i] at hp'
      linarith [hb' j]

end BOSTwoAux

open BOSTwoAux in
theorem solution {P : Type*} [Fintype P] [DecidableEq P] (I : Instance 2 P) (Q : Finset P)
    (hQ : IsBOSOutcome I I.budget (fun _ => I.budget / 2) ∅ Q) :
    ∀ i : Fin 2, ∀ p ∈ I.approvals i \ Q,
      I.budget / 2 < costSatisfaction I i Q + I.cost p := by
  obtain ⟨bf, hrun⟩ := hQ
  intro i p hp
  rw [Finset.mem_sdiff] at hp
  obtain ⟨hpi, hpQ⟩ := hp
  by_contra hviol
  push_neg at hviol
  have hB := I.budget_pos
  have hb0 : ∀ k : Fin 2, 0 ≤ (fun _ => I.budget / 2) k := fun _ => by positivity
  set j : Fin 2 := if i = 0 then 1 else 0 with hjdef
  have hij : i ≠ j := by fin_cases i <;> simp [hjdef]
  have hall : ∀ k : Fin 2, k = i ∨ k = j := by
    intro k; fin_cases i <;> fin_cases k <;> simp [hjdef]
  have hspend := (bos_voter_spending_le_cost_satisfaction I I.budget _ hb0 ∅ bf Q hrun i).2.2
  rw [Finset.sdiff_empty] at hspend
  have hc := I.cost_pos p
  have hsat : 0 ≤ costSatisfaction I i Q := Finset.sum_nonneg fun q _ => (I.cost_pos q).le
  exact key I i j hij hall p hpi I.budget _ ∅ bf Q hrun hb0
    ⟨Finset.notMem_empty _, by simp [costSet]; linarith⟩
    (by linarith)
    (by simp [costSet])
    hviol hpQ
