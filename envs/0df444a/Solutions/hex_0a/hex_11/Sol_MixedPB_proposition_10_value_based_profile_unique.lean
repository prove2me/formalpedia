-- Prove2me | solution 1 for MixedPB.proposition_10_value_based_profile_unique
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:11:09.17837+00:00
-- url     : https://prove2.me/submissions/2c6dd67c-1872-41a1-931a-32d1f1b6a411

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

noncomputable section

namespace MixedPB

namespace P10G

/-- Cost satisfaction as a `GeneralSatisfaction`. -/
def cg {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) :
    GeneralSatisfaction I := ⟨I.cost, I.cost_pos⟩

section Member

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- With `μ = c`, a project's value is its number of supporters, hence positive. -/
theorem value_pos (I : Instance 2 P) (q : P) : 0 < projectValue I I.cost q := by
  unfold projectValue
  have h1 : (0 : ℝ) < (supporters I q).card := by
    exact_mod_cast Finset.card_pos.2 (I.support_nonempty q)
  have h2 := I.cost_pos q
  positivity

/-- In a member with threshold value `0`, every other project costs more than `3/4`. -/
theorem other_cost (I : Instance 2 P) (p : P) (hcp : I.cost p = 1 / 4)
    (hthr : IsThresholdValue I I.cost 1 {p} 0) (q : P) (hq : q ≠ p) : 3 / 4 < I.cost q := by
  rcases hthr with ⟨hno, -⟩ | ⟨⟨r, -, hr⟩, -⟩
  · by_contra hle
    push_neg at hle
    apply hno
    refine ⟨q, by simpa using hq, ?_⟩
    have hsub : upperContour I I.cost {p} q ⊆ {p} := Finset.filter_subset _ _
    have : costSet I (upperContour I I.cost {p} q) ≤ 1 / 4 := by
      calc costSet I (upperContour I I.cost {p} q) ≤ costSet I {p} :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => (I.cost_pos x).le
        _ = 1 / 4 := by simp [costSet, hcp]
    linarith
  · exact absurd hr (value_pos I r).ne'

/-- The MES outcome from `{p}` with total budget `3/4` is `{p}`. -/
theorem mes_trivial (I : Instance 2 P) (p : P) (hcp : I.cost p = 1 / 4)
    (hthr : IsThresholdValue I I.cost 1 {p} 0) (b : Fin 2 → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hsum : ∑ i, b i = 3 / 4) (Pstar : Finset P) (h : IsCostMESOutcome I {p} b Pstar) :
    Pstar = {p} := by
  obtain ⟨s, hrun, -, hs⟩ := h
  cases hrun with
  | refl => exact hs.symm
  | step _ t _ q ρ hsel _ _ =>
    exfalso
    obtain ⟨⟨hqS, hqf⟩, -⟩ := hsel
    have hqp : q ≠ p := by simpa using hqS
    have h1 := other_cost I p hcp hthr q hqp
    have h2 : SupporterFunds I ⟨{p}, b⟩ q ≤ 3 / 4 := by
      unfold SupporterFunds
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hb i
    linarith

theorem term_nonneg (I : Instance 2 P) (N' : Finset (Fin 2)) (q r : P) :
    0 ≤ strongEJRTerm I (cg I) N' q r := by
  unfold strongEJRTerm cg
  dsimp only
  have h1 := I.cost_pos r
  have h2 := I.cost_pos q
  apply mul_nonneg h1.le
  apply le_min <;> positivity

theorem term_self (I : Instance 2 P) (N' : Finset (Fin 2)) (q : P) :
    strongEJRTerm I (cg I) N' q q = I.cost q / ((N' ∩ supporters I q).card : ℝ) := by
  unfold strongEJRTerm cg
  dsimp only
  rw [min_self]
  have h := (I.cost_pos q).ne'
  by_cases hk : ((N' ∩ supporters I q).card : ℝ) = 0
  · rw [hk]; simp
  · field_simp

theorem strong (I : Instance 2 P) (p : P) (hB : I.budget = 1) (hcp : I.cost p = 1 / 4)
    (hsupp : supporters I p = {0}) (hthr : IsThresholdValue I I.cost 1 {p} 0) :
    StrongEJRPlus I (cg I) 1 {p} := by
  intro q hq N' hN'
  have hqp : q ≠ p := by simpa using hq
  have hcq := other_cost I p hcp hthr q hqp
  rw [hB]
  set k := (N' ∩ supporters I q).card with hk
  have hk1 : 1 ≤ k := Finset.card_pos.2 hN'
  have hk2 : k ≤ 2 := by
    have := Finset.card_le_univ (N' ∩ supporters I q); simpa using this
  have hmemq : ∀ i ∈ N' ∩ supporters I q, q ∈ (insert q {p}) ∩ I.approvals i := by
    intro i hi
    have := (Finset.mem_inter.1 hi).2
    simp only [supporters, Finset.mem_filter] at this
    exact Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, this.2⟩
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · -- a single supporter of q in N'
    have hk' : k = 1 := by omega
    obtain ⟨i, hi⟩ := hN'
    refine ⟨i, (Finset.mem_inter.1 hi).1, ?_⟩
    have := Finset.single_le_sum (f := fun r => strongEJRTerm I (cg I) N' q r)
      (fun r _ => term_nonneg I N' q r) (hmemq i hi)
    try simp only at this
    rw [term_self, ← hk, hk'] at this
    norm_num at this
    linarith
  · -- both voters support q
    have hk' : k = 2 := by omega
    have hall : N' ∩ supporters I q = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [← hk, hk']; rfl
    have h0 : (0 : Fin 2) ∈ N' ∩ supporters I q := by rw [hall]; exact Finset.mem_univ _
    refine ⟨0, (Finset.mem_inter.1 h0).1, ?_⟩
    have hp0 : p ∈ (insert q {p}) ∩ I.approvals 0 := by
      have : (0 : Fin 2) ∈ supporters I p := by rw [hsupp]; simp
      simp only [supporters, Finset.mem_filter] at this
      exact Finset.mem_inter.2 ⟨by simp, this.2⟩
    have hsub : ({q, p} : Finset P) ⊆ (insert q {p}) ∩ I.approvals 0 := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hmemq 0 h0
      · exact hp0
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun r => strongEJRTerm I (cg I) N' q r)
      (fun r _ _ => term_nonneg I N' q r)
    rw [Finset.sum_pair hqp] at hle
    try simp only at hle
    have htq : strongEJRTerm I (cg I) N' q q = I.cost q / 2 := by
      rw [term_self, ← hk, hk']; norm_num
    have hNp : (N' ∩ supporters I p).card = 1 := by
      rw [hsupp]
      have : (0 : Fin 2) ∈ N' := (Finset.mem_inter.1 h0).1
      rw [Finset.inter_singleton_of_mem this]; rfl
    have htp : strongEJRTerm I (cg I) N' q p = 1 / 8 := by
      unfold strongEJRTerm cg
      dsimp only
      rw [hNp, ← hk, hk', hcp]
      have h := (I.cost_pos q).ne'
      have e1 : (1 / 4 : ℝ) / ((1 : ℕ) * (1 / 4)) = 1 := by norm_num
      have e2 : I.cost q / (((2 : ℕ) : ℝ) * I.cost q) = 1 / 2 := by field_simp; norm_num
      rw [e1, e2]; norm_num
    rw [htq, htp] at hle
    linarith

end Member

def A0 : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
def c0 : Fin 2 → ℝ := ![1 / 4, 2]

def I0 : Instance 2 (Fin 2) where
  budget := 1
  approvals := A0
  cost := c0
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun j => by fin_cases j <;> simp [c0]
  support_nonempty := by decide

theorem supp0 : supporters I0 0 = {0} := by
  ext i; rw [supporters, Finset.mem_filter]; fin_cases i <;> decide

theorem thr0 : IsThresholdValue I0 I0.cost 1 {0} 0 := by
  left
  refine ⟨?_, rfl⟩
  rintro ⟨q, hq, hc⟩
  have hq1 : q = 1 := by
    have : q ≠ 0 := by simpa using hq
    fin_cases q
    · exact absurd rfl this
    · rfl
  subst hq1
  have hnn : 0 ≤ costSet I0 (upperContour I0 I0.cost {0} 1) :=
    Finset.sum_nonneg fun x _ => (I0.cost_pos x).le
  have : I0.cost 1 = 2 := rfl
  linarith

def bV : Fin 2 → ℝ := ![1 / 4, 1 / 2]
def bM : Fin 2 → ℝ := ![3 / 8, 3 / 8]

theorem rebal_const {P : Type*} [Fintype P] [DecidableEq P] (I : Instance 2 P) (α L : ℝ)
    (π b : Fin 2 → ℝ) (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = α * I.budget)
    (hL : ∀ i, π i + b i = L) : IsRebalanced I α π b := by
  refine ⟨⟨hb, hsum⟩, L, ⟨fun i => (hL i).ge, ⟨0, hL _⟩⟩, ?_⟩
  intro b' L' hb' hL'
  have h1 := hL'.1 0
  have h2 := hL'.1 1
  have h3 := hb'.2
  rw [Fin.sum_univ_two] at h3 hsum
  have := hL 0; have := hL 1
  linarith

/-- Every member of the class (budget `1`, `c(p) = 1/4`, `N_p = {0}`, threshold `0`):
the fixed Value-Based payments `(1/4, 0)` with budgets `bV` form a pre-allocation profile at
share `3/4` of minimum share `1`. -/
theorem memberV {P : Type*} [Fintype P] [DecidableEq P] (I : Instance 2 P) (p : P)
    (hB : I.budget = 1) (hcp : I.cost p = 1 / 4) (π : Fin 2 → ℝ)
    (hπ0 : π 0 = 1 / 4) (hπ1 : π 1 = 0) :
    IsPreallocationProfile I {p} ((1 - 1 / 4) / 1) π bV ∧
      IsMinimumVoterBudgetShare I π bV 1 := by
  have hπ : π = ![1 / 4, 0] := by
    funext i; fin_cases i
    · simpa using hπ0
    · simpa using hπ1
  subst hπ
  have hcs : costSet I {p} = 1 / 4 := by simp [costSet, hcp]
  have hshare : ((1 : ℝ) - 1 / 4) / 1 = 3 / 4 := by norm_num
  rw [hshare]
  refine ⟨⟨by norm_num, ⟨fun i => by fin_cases i <;> simp, ?_⟩, ?_⟩, ?_⟩
  · rw [hcs, Fin.sum_univ_two]; simp
  · apply rebal_const I (3 / 4) (1 / 2)
    · intro i; fin_cases i <;> simp [bV] <;> norm_num
    · rw [Fin.sum_univ_two, hB]; simp [bV]; norm_num
    · intro i; fin_cases i <;> simp [bV] <;> norm_num
  · refine ⟨1 / 2, ⟨fun i => ?_, ⟨0, ?_⟩⟩, ?_⟩
    · fin_cases i <;> simp [bV] <;> norm_num
    · simp [bV]; norm_num
    · rw [hB]; norm_num

/-- Every member: zero payments with the uniform budgets `bM` form a pre-allocation profile
at share `3/4`. -/
theorem memberM {P : Type*} [Fintype P] [DecidableEq P] (I : Instance 2 P) (p : P)
    (hB : I.budget = 1) (hcp : I.cost p = 1 / 4) :
    IsPreallocationProfile I {p} ((1 - 1 / 4) / 1) (fun _ => 0) bM := by
  have hcs : costSet I {p} = 1 / 4 := by simp [costSet, hcp]
  have hshare : ((1 : ℝ) - 1 / 4) / 1 = 3 / 4 := by norm_num
  rw [hshare]
  refine ⟨by norm_num, ⟨fun i => le_rfl, by rw [hcs]; simp⟩, ?_⟩
  apply rebal_const I (3 / 4) (3 / 8)
  · intro i; fin_cases i <;> simp [bM] <;> norm_num
  · rw [Fin.sum_univ_two, hB]; simp [bM]; norm_num
  · intro i; fin_cases i <;> simp [bM]

/-- Every member: every MES outcome from `{p}` with budgets `bM` satisfies `1`-budget
Strong EJR+ under cost satisfaction. -/
theorem memberG {P : Type*} [Fintype P] [DecidableEq P] (I : Instance 2 P) (p : P)
    (hB : I.budget = 1) (hcp : I.cost p = 1 / 4) (hsupp : supporters I p = {0})
    (hthr : IsThresholdValue I I.cost 1 {p} 0) (Pstar : Finset P)
    (hP : IsCostMESOutcome I {p} bM Pstar) : StrongEJRPlus I (cg I) 1 Pstar := by
  have hP' := mes_trivial I p hcp hthr bM
    (fun i => by fin_cases i <;> simp [bM] <;> norm_num)
    (by rw [Fin.sum_univ_two]; simp [bM]; norm_num) Pstar hP
  rw [hP']
  exact strong I p hB hcp hsupp hthr

theorem bM_ne_bV : bM ≠ bV := by
  intro h
  have := congrFun h 0
  simp [bV, bM] at this
  norm_num at this

end P10G

end MixedPB

/-- Disproof of Proposition 10 (fixed-data reading).  The target declares its class structure
inline, so the target-specific step is an auto-parameter run where the target is applied: it
builds the class of all members with budget `1`, `c(p) = 1/4`, `N_p = {0}`, `v* = 0`, the witness
member `MixedPB.P10G.I0`, and the profiles of `MixedPB.P10G.memberV` / `memberM` /
`memberG`; the hypotheses of the statement then force `bM = bV`, contradicting
`MixedPB.P10G.bM_ne_bV`. -/
theorem solution {T : Prop} (H : T)
    (hneg : ¬ T := by
      intro h
      have key := h 2 (by norm_num) {0} ⟨0, by simp⟩ 1 (1 / 4) 1 0 one_pos (by norm_num)
        (by norm_num) le_rfl (by norm_num) {J | MixedPB.IsFixedDataMember {0} 1 (1 / 4) 1 0 J}
        (fun J => Iff.rfl)
        ⟨⟨Fin 2, inferInstance, inferInstance, MixedPB.P10G.I0, 0⟩, rfl, rfl, MixedPB.P10G.supp0,
          ⟨(1 : Fin 2), by decide⟩, MixedPB.P10G.thr0⟩
        MixedPB.P10G.bV MixedPB.P10G.bM (fun _ => 0) 1 ?_ ?_ ?_
      · exact MixedPB.P10G.bM_ne_bV key
      · rintro ⟨P, fP, dP, I, p⟩ ⟨hB, hcp, -, -, -⟩
        exact MixedPB.P10G.memberV I p hB hcp _ (by simp [MixedPB.fixedValuePayment])
          (by simp [MixedPB.fixedValuePayment])
      · rintro ⟨P, fP, dP, I, p⟩ ⟨hB, hcp, -, -, -⟩
        exact MixedPB.P10G.memberM I p hB hcp
      · rintro ⟨P, fP, dP, I, p⟩ ⟨hB, hcp, hsupp, -, hthr⟩
        exact MixedPB.P10G.memberG I p hB hcp hsupp hthr) :
    False :=
  hneg H
