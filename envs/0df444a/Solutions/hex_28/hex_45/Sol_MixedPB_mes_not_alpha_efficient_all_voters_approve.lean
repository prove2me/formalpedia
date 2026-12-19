-- Prove2me | solution 1 for MixedPB.mes_not_alpha_efficient_all_voters_approve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:20:02.617658+00:00
-- url     : https://prove2.me/submissions/05ac0699-fdc9-407f-86cd-e1b7801510b2

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency

set_option autoImplicit false

namespace MixedPB
namespace MESIneff2

/-- `k + 1` voters. Voter `0` approves `g₀ = 0` and `g₁ = 1` (cost `2` each); every other
voter approves only `h = 2` (cost `1/k`). Budget `k + 1`, equal share `1`. -/
noncomputable def inst (k : ℕ) (hk : 1 ≤ k) : Instance (k + 1) (Fin 3) where
  budget := k + 1
  approvals := fun i => if i = 0 then {0, 1} else {2}
  cost := fun p => if p = 2 then 1 / (k : ℝ) else 2
  n_pos := by omega
  budget_pos := by positivity
  cost_pos := fun p => by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    split_ifs <;> positivity
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · have h : (⟨1, by omega⟩ : Fin (k + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      refine ⟨⟨1, by omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [if_neg h]; decide

variable {k : ℕ} {hk : 1 ≤ k}

lemma cg (j : Fin 3) (hj : j ≠ 2) : (inst k hk).cost j = 2 := by
  simp [inst, hj]
lemma ch : (inst k hk).cost 2 = 1 / (k : ℝ) := by simp [inst]

lemma supp_g (j : Fin 3) (hj : j ≠ 2) : supporters (inst k hk) j = {0} := by
  ext i
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases h : i = 0
  · subst h; fin_cases j <;> simp_all [inst]
  · fin_cases j <;> simp_all [inst]

lemma supp_h : supporters (inst k hk) 2 = Finset.univ.erase 0 := by
  ext i
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    and_true]
  by_cases h : i = 0 <;> simp [inst, h]

lemma card_h : (supporters (inst k hk) 2).card = k := by
  rw [supp_h, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp

lemma kpos' (h : 1 ≤ k) : (0 : ℝ) < k := by exact_mod_cast h

lemma g_not_purch (s : MESState (k + 1) (Fin 3)) (hs : s.remaining 0 = 1) (j : Fin 3)
    (hj : j ≠ 2) : ¬ MESPurchasable (inst k hk) s j := by
  rintro ⟨_, hp⟩
  rw [SupporterFunds, supp_g j hj, Finset.sum_singleton, hs, cg j hj] at hp
  norm_num at hp

noncomputable def s0 : MESState (k + 1) (Fin 3) := ⟨∅, fun _ => 1⟩

lemma h_purch : MESPurchasable (inst k hk) s0 2 := by
  refine ⟨by simp [s0], ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [SupporterFunds, ch]
  simp only [s0, Finset.sum_const, nsmul_eq_mul, mul_one, card_h]
  rw [div_le_iff₀ (kpos' hk)]; nlinarith

lemma rate_ge (σ : ℝ) (h : MESRate (inst k hk) (inst k hk).cost s0 2 σ) : 1 / (k : ℝ) ≤ σ := by
  obtain ⟨_, hs⟩ := h
  simp only [s0, Finset.sum_const, nsmul_eq_mul, card_h, ch] at hs
  have hk0 := kpos' hk
  have hm : 1 / (k : ℝ) / k ≤ σ * (1 / k) := by
    rw [div_le_iff₀ hk0]
    have := min_le_right 1 (σ * (1 / (k : ℝ)))
    nlinarith
  have : 1 / (k : ℝ) / k = (1 / k) * (1 / k) := by ring
  rw [this] at hm
  have hpos : (0 : ℝ) < 1 / k := by positivity
  nlinarith

lemma least : IsLeastMESRate (inst k hk) (inst k hk).cost s0 2 (1 / (k : ℝ)) := by
  refine ⟨⟨by positivity, ?_⟩, fun σ h => rate_ge σ h⟩
  have hk0 := kpos' hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [s0, Finset.sum_const, nsmul_eq_mul, card_h, ch]
  have hle : 1 / (k : ℝ) * (1 / k) ≤ 1 := by
    rw [div_mul_div_comm, one_mul, div_le_one (by positivity)]; nlinarith
  rw [min_eq_right hle]; field_simp

lemma sel_h : MESSelects (inst k hk) (inst k hk).cost s0 2 (1 / (k : ℝ)) := by
  refine ⟨h_purch, least, fun q σ hq hσ => ?_⟩
  by_cases hq2 : q = 2
  · subst hq2; exact rate_ge σ hσ.1
  · exact absurd hq (g_not_purch s0 rfl q hq2)

lemma after_rem0 (ρ : ℝ) : (mesNext (inst k hk) (inst k hk).cost s0 2 ρ).remaining 0 = 1 := by
  simp [mesNext, supp_h, s0]

lemma after_chosen (ρ : ℝ) : (mesNext (inst k hk) (inst k hk).cost s0 2 ρ).chosen = {2} := by
  simp [mesNext, s0]

lemma run_from_after {ρ : ℝ} {s : MESState (k + 1) (Fin 3)}
    (h : MESRun (inst k hk) (inst k hk).cost (mesNext (inst k hk) (inst k hk).cost s0 2 ρ) s) :
    s = mesNext (inst k hk) (inst k hk).cost s0 2 ρ := by
  cases h with
  | refl => rfl
  | step _ _ _ q σ hsel =>
    have hq : q ≠ 2 := by
      intro hq; subst hq; have := hsel.1.1; rw [after_chosen] at this; simp at this
    exact absurd hsel.1 (g_not_purch _ (after_rem0 ρ) q hq)

lemma terminal_after (ρ : ℝ) : MESTerminal (inst k hk) (mesNext (inst k hk) (inst k hk).cost s0 2 ρ) := by
  intro p hp
  have hp2 : p ≠ 2 := by intro h; subst h; rw [after_chosen] at hp; simp at hp
  rw [SupporterFunds, supp_g p hp2, Finset.sum_singleton, after_rem0, cg p hp2]; norm_num

lemma outcome_eq {Q : Finset (Fin 3)}
    (h : IsCostMESOutcome (inst k hk) ∅ (fun _ => 1) Q) : Q = {2} := by
  obtain ⟨s, hrun, hterm, hQ⟩ := h
  cases hrun with
  | refl =>
    exfalso
    have := hterm 2 (by simp)
    have hp := (h_purch (k := k) (hk := hk)).2
    simp only [s0] at hp
    linarith
  | step _ t _ p ρ hsel ht hrest =>
    have hp : p = 2 := by
      by_contra hp; exact g_not_purch s0 rfl p hp hsel.1
    subst hp; subst ht
    rw [← hQ, run_from_after hrest, after_chosen]

lemma welfare_eq (S : Finset (Fin 3)) :
    welfare (inst k hk) S = costSet (inst k hk) (S ∩ {0, 1}) + k * costSet (inst k hk) (S ∩ {2}) := by
  unfold welfare costSatisfaction
  rw [Fin.sum_univ_succ]
  simp [inst, Fin.succ_ne_zero]

lemma cs_univ : costSet (inst k hk) Finset.univ = 4 + 1 / (k : ℝ) := by
  simp [costSet, Fin.sum_univ_three, inst]; norm_num

lemma w_h : welfare (inst k hk) {2} = 1 := by
  rw [welfare_eq]
  have h1 : ({2} : Finset (Fin 3)) ∩ {0, 1} = ∅ := by decide
  have h2 : ({2} : Finset (Fin 3)) ∩ {2} = {2} := by decide
  rw [h1, h2]; simp [costSet, inst]; field_simp [(kpos' hk).ne']

lemma w_univ : welfare (inst k hk) Finset.univ = 5 := by
  rw [welfare_eq]
  have h1 : (Finset.univ : Finset (Fin 3)) ∩ {0, 1} = {0, 1} := by decide
  have h2 : (Finset.univ : Finset (Fin 3)) ∩ {2} = {2} := by decide
  rw [h1, h2]; simp [costSet, inst]; field_simp [(kpos' hk).ne']; norm_num

lemma w_gh (p : Fin 3) (hp : p ≠ 2) : welfare (inst k hk) (insert p {2}) = 3 := by
  rw [welfare_eq]
  fin_cases p
  · have h1 : (insert (0 : Fin 3) {2} : Finset (Fin 3)) ∩ {0, 1} = {0} := by decide
    have h2 : (insert (0 : Fin 3) {2} : Finset (Fin 3)) ∩ {2} = {2} := by decide
    simp only [Fin.zero_eta] at h1 h2 ⊢
    rw [h1, h2]; simp [costSet, inst]; field_simp [(kpos' hk).ne']; norm_num
  · have h1 : (insert (1 : Fin 3) {2} : Finset (Fin 3)) ∩ {0, 1} = {1} := by decide
    have h2 : (insert (1 : Fin 3) {2} : Finset (Fin 3)) ∩ {2} = {2} := by decide
    simp only [Fin.mk_one] at h1 h2 ⊢
    rw [h1, h2]; simp [costSet, inst]; field_simp [(kpos' hk).ne']; norm_num
  · exact absurd rfl hp

end MESIneff2
end MixedPB

open MixedPB MixedPB.MESIneff2 in
theorem solution (α : ℝ) (hα0 : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∀ i, (I.approvals i).Nonempty) ∧
      (∃ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q) ∧
      ∀ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q →
        ¬ EfficientUpToOne I (α * I.budget) Q := by
  set k := ⌈5 / α⌉₊ + 1 with hkdef
  have hk : 1 ≤ k := by omega
  have hb : (fun _ => (inst k hk).budget / ((k + 1 : ℕ) : ℝ)) =
      (fun _ : Fin (k + 1) => (1 : ℝ)) := by
    funext i; simp only [inst]; push_cast; field_simp
  refine ⟨k + 1, 3, inst k hk, fun i => ?_, ⟨{2}, ?_⟩, ?_⟩
  · by_cases h : i = 0 <;> simp [inst, h]
  · rw [hb]
    exact ⟨_, MESRun.step _ _ _ 2 _ sel_h rfl (MESRun.refl _), terminal_after _, after_chosen _⟩
  · rw [hb]
    intro Q hQ
    rw [outcome_eq hQ]
    have hk0 : (0 : ℝ) < k := kpos' hk
    have hfeas : FeasibleAt (inst k hk) (α * (inst k hk).budget) Finset.univ := by
      unfold FeasibleAt; rw [cs_univ]
      have h1 : 5 / α ≤ ((⌈5 / α⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have hkc : ((k : ℕ) : ℝ) = ((⌈5 / α⌉₊ : ℕ) : ℝ) + 1 := by rw [hkdef]; push_cast; ring
      have h2 : 5 ≤ α * k := by
        rw [hkc]; rw [div_le_iff₀ hα0] at h1; nlinarith
      have h3 : 1 / (k : ℝ) ≤ 1 := by
        rw [div_le_one hk0]; exact_mod_cast hk
      show 4 + 1 / (k : ℝ) ≤ α * ((k : ℝ) + 1); nlinarith
    rintro (hopt | ⟨p, hp, hpw⟩)
    · have := hopt _ hfeas; rw [w_univ, w_h] at this; norm_num at this
    · have hp2 : p ≠ 2 := by intro h; subst h; simp at hp
      have := hpw _ hfeas; rw [w_univ, w_gh p hp2] at this; norm_num at this
