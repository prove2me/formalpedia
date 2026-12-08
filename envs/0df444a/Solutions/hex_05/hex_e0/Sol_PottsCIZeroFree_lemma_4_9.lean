-- Prove2me | solution 1 for PottsCIZeroFree.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T09:40:39.370344+00:00
-- url     : https://prove2.me/submissions/e8389297-db15-4af2-9ad1-e569e4f5a547

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_5e.hex_59.Def_PottsCIZeroFree_CouplingIndependent
import Definitions.hex_1c.hex_a1.Def_PottsCIZeroFree_softKernel

open Classical

set_option linter.unusedSectionVars false

namespace PottsCIZeroFree

open MarkovMixing

/-! ## Transportation distance: couplings, triangle inequality, mixtures -/

section l49_transport

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem l49_W_le_cost {ρ : V → V → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) {μ ν : V → ℝ} {q : V × V → ℝ}
    (hq : IsCoupling μ ν q) :
    transportDist ρ μ ν ≤ ∑ p : V × V, ρ p.1 p.2 * q p := by
  unfold transportDist
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro e ⟨q', hq', rfl⟩
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hρ _ _) (hq'.1.1 p)
  · exact ⟨q, hq, rfl⟩

theorem l49_W_nonneg {ρ : V → V → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) (μ ν : V → ℝ) :
    0 ≤ transportDist ρ μ ν := by
  unfold transportDist
  apply Real.sInf_nonneg
  rintro e ⟨q', hq', rfl⟩
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hρ _ _) (hq'.1.1 p)

theorem l49_prod_coupling {μ ν : V → ℝ} (hμ : IsDist μ) (hν : IsDist ν) :
    IsCoupling μ ν (fun p => μ p.1 * ν p.2) := by
  refine ⟨⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, hν.2, hμ.2]
  · intro x
    simp [← Finset.mul_sum, hν.2]
  · intro y
    simp [← Finset.sum_mul, hμ.2]

theorem l49_exists_coupling_lt (ρ : V → V → ℝ) {μ ν : V → ℝ} (hμ : IsDist μ) (hν : IsDist ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : V × V → ℝ, IsCoupling μ ν q ∧
      ∑ p : V × V, ρ p.1 p.2 * q p < transportDist ρ μ ν + ε := by
  have hne : ({e : ℝ | ∃ q : V × V → ℝ, IsCoupling μ ν q ∧
      e = ∑ p : V × V, ρ p.1 p.2 * q p}).Nonempty :=
    ⟨_, _, l49_prod_coupling hμ hν, rfl⟩
  obtain ⟨e, ⟨q, hq, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨q, hq, he⟩

theorem l49_diag_coupling {μ : V → ℝ} (hμ : IsDist μ) :
    IsCoupling μ μ (fun p => if p.1 = p.2 then μ p.1 else 0) := by
  refine ⟨⟨fun p => by dsimp only; split_ifs <;> simp [hμ.1], ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simpa using hμ.2
  · intro x
    simp
  · intro y
    simp [eq_comm]

theorem l49_glue_left {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) (x y : V) :
    ∑ z, q₁ (x, y) * q₂ (y, z) / lam y = q₁ (x, y) := by
  rw [← Finset.sum_div, ← Finset.mul_sum, h₂.2.1 y]
  by_cases hy : lam y = 0
  · have : q₁ (x, y) = 0 := by
      have hs := h₁.2.2 y
      rw [hy] at hs
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h₁.1.1 (i, y))).1 hs x
        (Finset.mem_univ _)
    simp [this]
  · field_simp

theorem l49_glue_right {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) (y z : V) :
    ∑ x, q₁ (x, y) * q₂ (y, z) / lam y = q₂ (y, z) := by
  rw [← Finset.sum_div, ← Finset.sum_mul, h₁.2.2 y]
  by_cases hy : lam y = 0
  · have : q₂ (y, z) = 0 := by
      have hs := h₂.2.1 y
      rw [hy] at hs
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h₂.1.1 (y, i))).1 hs z
        (Finset.mem_univ _)
    simp [this]
  · field_simp

theorem l49_glue_coupling {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) :
    IsCoupling μ ν (fun p => ∑ y, q₁ (p.1, y) * q₂ (y, p.2) / lam y) := by
  have hlam : ∀ y, 0 ≤ lam y := fun y => by
    rw [← h₁.2.2 y]; exact Finset.sum_nonneg fun i _ => h₁.1.1 _
  have hm1 : ∀ x, ∑ z, ∑ y, q₁ (x, y) * q₂ (y, z) / lam y = μ x := by
    intro x
    rw [Finset.sum_comm]
    simp only [l49_glue_left h₁ h₂]
    exact h₁.2.1 x
  have hm2 : ∀ z, ∑ x, ∑ y, q₁ (x, y) * q₂ (y, z) / lam y = ν z := by
    intro z
    rw [Finset.sum_comm]
    simp only [l49_glue_right h₁ h₂]
    exact h₂.2.2 z
  refine ⟨⟨fun p => Finset.sum_nonneg fun y _ =>
    div_nonneg (mul_nonneg (h₁.1.1 _) (h₂.1.1 _)) (hlam y), ?_⟩, hm1, hm2⟩
  rw [Fintype.sum_prod_type]
  simp only [hm1]
  rw [← h₁.1.2, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => (h₁.2.1 x).symm

theorem l49_three_sum_le {ρ : V → V → ℝ} (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c)
    (r : V → V → V → ℝ) (hr0 : ∀ x y z, 0 ≤ r x y z) (a b : V → V → ℝ)
    (hL : ∀ x y, ∑ z, r x y z = a x y) (hR : ∀ y z, ∑ x, r x y z = b y z) :
    ∑ x, ∑ z, ρ x z * ∑ y, r x y z ≤
      ∑ x, ∑ y, ρ x y * a x y + ∑ y, ∑ z, ρ y z * b y z := by
  calc ∑ x, ∑ z, ρ x z * ∑ y, r x y z
      = ∑ x, ∑ z, ∑ y, ρ x z * r x y z := by simp only [Finset.mul_sum]
    _ ≤ ∑ x, ∑ z, ∑ y, (ρ x y * r x y z + ρ y z * r x y z) := by
        gcongr with x _ z _ y _
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (hρ x y z) (hr0 x y z)
    _ = ∑ x, ∑ z, ∑ y, ρ x y * r x y z + ∑ x, ∑ z, ∑ y, ρ y z * r x y z := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ x, ∑ y, ∑ z, ρ x y * r x y z + ∑ y, ∑ z, ∑ x, ρ y z * r x y z := by
        congr 1
        · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl fun z _ => Finset.sum_comm]
          exact Finset.sum_comm
    _ = ∑ x, ∑ y, ρ x y * a x y + ∑ y, ∑ z, ρ y z * b y z := by
        simp only [← Finset.mul_sum, hL, hR]

theorem l49_glue_cost {ρ : V → V → ℝ} (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c)
    {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) :
    ∑ p : V × V, ρ p.1 p.2 * (∑ y, q₁ (p.1, y) * q₂ (y, p.2) / lam y) ≤
      ∑ p : V × V, ρ p.1 p.2 * q₁ p + ∑ p : V × V, ρ p.1 p.2 * q₂ p := by
  have hlam : ∀ y, 0 ≤ lam y := fun y => by
    rw [← h₁.2.2 y]; exact Finset.sum_nonneg fun i _ => h₁.1.1 _
  have := l49_three_sum_le hρ (fun x y z => q₁ (x, y) * q₂ (y, z) / lam y)
    (fun x y z => div_nonneg (mul_nonneg (h₁.1.1 _) (h₂.1.1 _)) (hlam y))
    (fun x y => q₁ (x, y)) (fun y z => q₂ (y, z)) (l49_glue_left h₁ h₂) (l49_glue_right h₁ h₂)
  simpa only [Fintype.sum_prod_type] using this

/-- Triangle inequality for the transportation distance. -/
theorem l49_W_triangle {ρ : V → V → ℝ} (hρ0 : ∀ a b, 0 ≤ ρ a b)
    (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c) {μ lam ν : V → ℝ} (hμ : IsDist μ) (hlam : IsDist lam)
    (hν : IsDist ν) :
    transportDist ρ μ ν ≤ transportDist ρ μ lam + transportDist ρ lam ν := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨q₁, h₁, c₁⟩ := l49_exists_coupling_lt ρ hμ hlam (half_pos hε)
  obtain ⟨q₂, h₂, c₂⟩ := l49_exists_coupling_lt ρ hlam hν (half_pos hε)
  calc transportDist ρ μ ν ≤ _ := l49_W_le_cost hρ0 (l49_glue_coupling h₁ h₂)
    _ ≤ _ := l49_glue_cost hρ h₁ h₂
    _ < _ := by linarith

/-- The distance of a distribution to itself vanishes. -/
theorem l49_W_self {c : V → V → ℝ} (hc : ∀ a b, 0 ≤ c a b) (hcd : ∀ a, c a a = 0)
    {μ : V → ℝ} (hμ : IsDist μ) : transportDist c μ μ = 0 := by
  apply le_antisymm _ (l49_W_nonneg hc μ μ)
  refine (l49_W_le_cost hc (l49_diag_coupling hμ)).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  by_cases h : x = y
  · subst h; simp [hcd]
  · simp [h]

/-- A mixture of distributions is a distribution. -/
theorem l49_mix_dist {I : Type*} [Fintype I] {w : I → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {μ : I → V → ℝ} (hμ : ∀ i, IsDist (μ i)) :
    IsDist (fun y => ∑ i, w i * μ i y) := by
  refine ⟨fun y => Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) ((hμ i).1 y), ?_⟩
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, fun i => (hμ i).2, mul_one, hw1]

/-- Convexity of the transportation distance under a common mixture. -/
theorem l49_W_mix {I : Type*} [Fintype I] {c : V → V → ℝ} (hc : ∀ a b, 0 ≤ c a b)
    {w : I → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {μ ν : I → V → ℝ}
    (hμ : ∀ i, IsDist (μ i)) (hν : ∀ i, IsDist (ν i)) :
    transportDist c (fun y => ∑ i, w i * μ i y) (fun y => ∑ i, w i * ν i y) ≤
      ∑ i, w i * transportDist c (μ i) (ν i) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hex : ∀ i, ∃ q : V × V → ℝ, IsCoupling (μ i) (ν i) q ∧
      ∑ s : V × V, c s.1 s.2 * q s < transportDist c (μ i) (ν i) + ε :=
    fun i => l49_exists_coupling_lt c (hμ i) (hν i) hε
  choose q hq hcost using hex
  have hQ : IsCoupling (fun y => ∑ i, w i * μ i y) (fun y => ∑ i, w i * ν i y)
      (fun s => ∑ i, w i * q i s) := by
    refine ⟨⟨fun s => Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) ((hq i).1.1 s), ?_⟩,
      ?_, ?_⟩
    · rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, fun i => (hq i).1.2, mul_one, hw1]
    · intro a
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, fun i => (hq i).2.1 a]
    · intro b
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, fun i => (hq i).2.2 b]
  calc transportDist c _ _ ≤ ∑ s : V × V, c s.1 s.2 * ∑ i, w i * q i s := l49_W_le_cost hc hQ
    _ = ∑ i, w i * ∑ s : V × V, c s.1 s.2 * q i s := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ∑ i, w i * (transportDist c (μ i) (ν i) + ε) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcost i).le (hw0 i)
    _ = ∑ i, w i * transportDist c (μ i) (ν i) + ε := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]

/-- Mixture of two pairs with common weights `t, 1 - t`. -/
theorem l49_W_mix2 {c : V → V → ℝ} (hc : ∀ a b, 0 ≤ c a b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {μ μ' ν ν' : V → ℝ} (hμ : IsDist μ) (hμ' : IsDist μ') (hν : IsDist ν) (hν' : IsDist ν') :
    transportDist c (fun y => t * μ y + (1 - t) * μ' y) (fun y => t * ν y + (1 - t) * ν' y) ≤
      t * transportDist c μ ν + (1 - t) * transportDist c μ' ν' := by
  have h := l49_W_mix hc (w := fun b : Bool => if b then t else 1 - t)
    (fun b => by cases b <;> simp <;> linarith) (by simp)
    (μ := fun b => if b then μ else μ') (ν := fun b => if b then ν else ν')
    (fun b => by cases b <;> simpa) (fun b => by cases b <;> simpa)
  simpa [Fintype.sum_bool, add_comm] using h

/-- The two-point law `p δ_a + (1 - p) δ_b`. -/
noncomputable def l49_two (p : ℝ) (a b : V) : V → ℝ :=
  fun y => p * (if y = a then 1 else 0) + (1 - p) * (if y = b then 1 else 0)

theorem l49_two_dist {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : V) : IsDist (l49_two p a b) := by
  refine ⟨fun y => ?_, ?_⟩
  · unfold l49_two
    split_ifs <;> nlinarith
  · simp [l49_two, Finset.sum_add_distrib]

theorem l49_sum_pd1 (x a b : V) :
    ∑ y, (if (x, y) = (a, b) then (1 : ℝ) else 0) = if x = a then 1 else 0 := by
  by_cases h : x = a
  · subst h; simp
  · simp [h]

theorem l49_sum_pd2 (y a b : V) :
    ∑ x, (if (x, y) = (a, b) then (1 : ℝ) else 0) = if y = b then 1 else 0 := by
  by_cases h : y = b
  · subst h; simp
  · simp [h]

/-- Two two-point laws with common atoms: transport cost at most `(p - p') c(a, b)`. -/
theorem l49_W_two {c : V → V → ℝ} (hc : ∀ a b, 0 ≤ c a b) {p p' : ℝ} (hp' : 0 ≤ p')
    (hpp : p' ≤ p) (hp1 : p ≤ 1) (a b : V) (ha : c a a = 0) (hb : c b b = 0) :
    transportDist c (l49_two p a b) (l49_two p' a b) ≤ (p - p') * c a b := by
  let Q : V × V → ℝ := fun s =>
    p' * (if s = (a, a) then 1 else 0) + (p - p') * (if s = (a, b) then 1 else 0) +
      (1 - p) * (if s = (b, b) then 1 else 0)
  have hQ : IsCoupling (l49_two p a b) (l49_two p' a b) Q := by
    refine ⟨⟨fun s => ?_, ?_⟩, ?_, ?_⟩
    · simp only [Q]
      split_ifs <;> nlinarith
    · simp only [Q, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
    · intro x
      simp only [Q, Finset.sum_add_distrib, ← Finset.mul_sum, l49_sum_pd1, l49_two]
      ring
    · intro y
      simp only [Q, Finset.sum_add_distrib, ← Finset.mul_sum, l49_sum_pd2, l49_two]
      ring
  refine (l49_W_le_cost hc hQ).trans (le_of_eq ?_)
  simp only [Q, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [ha, hb]
  ring

end l49_transport


/-! ## Hamming distance and Kempe components -/

section l49_kempe

variable {W : Type*} [Fintype W] {q : ℕ}

theorem l49_ham_nonneg (X Y : W → Fin q) : 0 ≤ ham X Y := Nat.cast_nonneg _

theorem l49_ham_self (X : W → Fin q) : ham X X = 0 := by simp [ham]

theorem l49_ham_tri (X Y Z : W → Fin q) : ham X Z ≤ ham X Y + ham Y Z := by
  unfold ham
  have h : {u | X u ≠ Z u} ⊆ {u | X u ≠ Y u} ∪ {u | Y u ≠ Z u} := by
    intro u hu
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hu ⊢
    by_contra h
    push Not at h
    exact hu (h.1.trans h.2)
  exact_mod_cast (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)

theorem l49_comp_self {E : SimpleGraph W} {σ : W → Fin q} {u : W} {c : Fin q} :
    u ∈ kempeComp E σ u c := SimpleGraph.Reachable.refl u

theorem l49_comp_color {E : SimpleGraph W} {σ : W → Fin q} {u : W} {c : Fin q} {w : W}
    (h : w ∈ kempeComp E σ u c) : σ w = σ u ∨ σ w = c := by
  have key : ∀ a b (p : (kempeGraph E σ u c).Walk a b), a = b ∨ (σ a = σ u ∨ σ a = c) := by
    intro a b p
    cases p with
    | nil => exact Or.inl rfl
    | cons hadj _ =>
      right
      simp only [kempeGraph, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj] at hadj
      tauto
  have h' : (kempeGraph E σ u c).Reachable u w := h
  obtain ⟨p⟩ := h'
  rcases key w u p.reverse with h1 | h1
  · rw [h1]; left; rfl
  · exact h1

theorem l49_comp_eq {E : SimpleGraph W} {σ : W → Fin q} {u u₀ : W} {c c₀ : Fin q}
    (hpair : ∀ z, (z = σ u ∨ z = c) ↔ (z = σ u₀ ∨ z = c₀)) (hu₀ : u₀ ∈ kempeComp E σ u c) :
    kempeComp E σ u c = kempeComp E σ u₀ c₀ := by
  have hrel : (fun a b => (σ a = σ u ∨ σ a = c) ∧ (σ b = σ u ∨ σ b = c)) =
      (fun a b => (σ a = σ u₀ ∨ σ a = c₀) ∧ (σ b = σ u₀ ∨ σ b = c₀)) := by
    funext a b
    rw [hpair (σ a), hpair (σ b)]
  have hG : kempeGraph E σ u c = kempeGraph E σ u₀ c₀ := by
    unfold kempeGraph
    rw [hrel]
  have hr : (kempeGraph E σ u c).Reachable u u₀ := hu₀
  rw [hG] at hr
  ext w
  simp only [kempeComp, Set.mem_ofPred_eq]
  rw [hG]
  exact ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩

theorem l49_ham_swap_le (E : SimpleGraph W) (σ : W → Fin q) (u : W) (c : Fin q) :
    ham (kempeSwap E σ u c) σ ≤ ((kempeComp E σ u c).ncard : ℝ) := by
  unfold ham
  have hsub : {w | kempeSwap E σ u c w ≠ σ w} ⊆ kempeComp E σ u c := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    by_contra hn
    exact hw (by simp [kempeSwap, hn])
  exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)

theorem l49_comp_card_pos (E : SimpleGraph W) (σ : W → Fin q) (u : W) (c : Fin q) :
    1 ≤ (kempeComp E σ u c).ncard := by
  rw [Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero (Set.toFinite _)]
  exact Set.nonempty_iff_ne_empty.mp ⟨u, l49_comp_self⟩

end l49_kempe

/-! ## Acceptance probabilities and the hard flip kernel -/

section l49_flip

variable {W : Type*} [Fintype W] {q : ℕ}

theorem l49_ratio_nonneg {ρ : ℕ → ℝ} (hρ : IsProfile ρ) (n : ℕ) : 0 ≤ ρ n / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact div_nonneg (hρ n h).1 (Nat.cast_nonneg _)

theorem l49_ratio_le_one {ρ : ℕ → ℝ} (hρ : IsProfile ρ) (n : ℕ) : ρ n / (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [div_le_one (by linarith)]
    exact (hρ n h).2.trans hn

theorem l49_acc_nonneg {ρ : ℕ → ℝ} (hρ : IsProfile ρ) (E : SimpleGraph W)
    (L : W → Set (Fin q)) (X : W → Fin q) (u : W) (c : Fin q) :
    0 ≤ acceptProb ρ E L X u c := by
  unfold acceptProb
  split_ifs
  · exact le_refl 0
  · exact l49_ratio_nonneg hρ _
  · exact le_refl 0

theorem l49_acc_le_one {ρ : ℕ → ℝ} (hρ : IsProfile ρ) (E : SimpleGraph W)
    (L : W → Set (Fin q)) (X : W → Fin q) (u : W) (c : Fin q) :
    acceptProb ρ E L X u c ≤ 1 := by
  unfold acceptProb
  split_ifs
  · exact zero_le_one
  · exact l49_ratio_le_one hρ _
  · exact zero_le_one

theorem l49_acc_mono {ρ : ℕ → ℝ} (hρ : IsProfile ρ) (E : SimpleGraph W)
    {L L' : W → Set (Fin q)} (h : ∀ w, L' w ⊆ L w) (X : W → Fin q) (u : W) (c : Fin q) :
    acceptProb ρ E L' X u c ≤ acceptProb ρ E L X u c := by
  unfold acceptProb
  by_cases hc : c = X u
  · simp [hc]
  · rw [if_neg hc, if_neg hc]
    by_cases h' : ∀ w, kempeSwap E X u c w ∈ L' w
    · rw [if_pos h', if_pos (fun w => h w (h' w))]
    · rw [if_neg h']
      split_ifs
      · exact l49_ratio_nonneg hρ _
      · exact le_refl 0

theorem l49_update_sub (L : W → Set (Fin q)) (u₀ : W) (c₀ : Fin q) (w : W) :
    Function.update L u₀ (L u₀ \ {c₀}) w ⊆ L w := by
  by_cases hw : w = u₀
  · subst hw; rw [Function.update_self]; exact Set.sdiff_subset
  · rw [Function.update_of_ne hw]

/-- The proposal-wise sensitivity of the acceptance probability to deleting `c₀` from the
list of `u₀`: only the proposals of the component `S_σ(u₀, c₀)` can be affected. -/
theorem l49_key {ρ : ℕ → ℝ} (hρ : IsProfile ρ) (E : SimpleGraph W) (L : W → Set (Fin q))
    (u₀ : W) (c₀ : Fin q) (σ : W → Fin q) (hσ : σ u₀ ≠ c₀) (u : W) (c : Fin q) :
    (acceptProb ρ E L σ u c - acceptProb ρ E (Function.update L u₀ (L u₀ \ {c₀})) σ u c) *
        ham (kempeSwap E σ u c) σ ≤
      if u ∈ kempeComp E σ u₀ c₀ ∧ c = (if σ u = σ u₀ then c₀ else σ u₀) then
        ρ (kempeComp E σ u₀ c₀).ncard else 0 := by
  have hS1 := l49_comp_card_pos E σ u₀ c₀
  have hR0 : 0 ≤ (if u ∈ kempeComp E σ u₀ c₀ ∧ c = (if σ u = σ u₀ then c₀ else σ u₀) then
      ρ (kempeComp E σ u₀ c₀).ncard else 0) := ite_nonneg (hρ _ hS1).1 le_rfl
  unfold acceptProb
  by_cases hc : c = σ u
  · simp only [if_pos hc, sub_self, zero_mul]; exact hR0
  rw [if_neg hc, if_neg hc]
  by_cases hL : ∀ w, kempeSwap E σ u c w ∈ L w
  swap
  · have hL' : ¬ ∀ w, kempeSwap E σ u c w ∈ Function.update L u₀ (L u₀ \ {c₀}) w := by
      intro h; apply hL; intro w; exact l49_update_sub L u₀ c₀ w (h w)
    rw [if_neg hL, if_neg hL', sub_zero, zero_mul]; exact hR0
  by_cases h0 : kempeSwap E σ u c u₀ = c₀
  swap
  · have hL' : ∀ w, kempeSwap E σ u c w ∈ Function.update L u₀ (L u₀ \ {c₀}) w := by
      intro w
      by_cases hw : w = u₀
      · subst hw; rw [Function.update_self]; exact ⟨hL w, h0⟩
      · rw [Function.update_of_ne hw]; exact hL w
    rw [if_pos hL, if_pos hL', sub_self, zero_mul]; exact hR0
  have hL' : ¬ ∀ w, kempeSwap E σ u c w ∈ Function.update L u₀ (L u₀ \ {c₀}) w := by
    intro h; have := h u₀; rw [Function.update_self] at this; exact this.2 h0
  rw [if_pos hL, if_neg hL', sub_zero]
  have hu₀ : u₀ ∈ kempeComp E σ u c := by
    by_contra hn
    apply hσ
    have : kempeSwap E σ u c u₀ = σ u₀ := by simp [kempeSwap, hn]
    rw [← this, h0]
  have hsw : kempeSwap E σ u c u₀ = if σ u₀ = σ u then c else σ u := by
    simp [kempeSwap, hu₀]
  rw [h0] at hsw
  have hcol := l49_comp_color hu₀
  have hpair : ∀ z, (z = σ u ∨ z = c) ↔ (z = σ u₀ ∨ z = c₀) := by
    intro z
    by_cases h : σ u₀ = σ u
    · rw [if_pos h] at hsw
      rw [h, hsw]
    · rw [if_neg h] at hsw
      have hc' : σ u₀ = c := hcol.resolve_left h
      rw [hc', hsw]
      exact or_comm
  have hcomp := l49_comp_eq hpair hu₀
  have hloc : u ∈ kempeComp E σ u₀ c₀ ∧ c = (if σ u = σ u₀ then c₀ else σ u₀) := by
    refine ⟨hcomp ▸ l49_comp_self, ?_⟩
    by_cases h : σ u = σ u₀
    · rw [if_pos h]
      rw [if_pos h.symm] at hsw
      exact hsw.symm
    · rw [if_neg h]
      exact (hcol.resolve_left (Ne.symm h)).symm
  rw [if_pos hloc]
  have hham := l49_ham_swap_le E σ u c
  rw [hcomp] at hham ⊢
  have hs0 : ((kempeComp E σ u₀ c₀).ncard : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (kempeComp E σ u₀ c₀).ncard := by exact_mod_cast hS1
    linarith
  calc ρ (kempeComp E σ u₀ c₀).ncard / ((kempeComp E σ u₀ c₀).ncard : ℝ) *
        ham (kempeSwap E σ u c) σ
      ≤ ρ (kempeComp E σ u₀ c₀).ncard / ((kempeComp E σ u₀ c₀).ncard : ℝ) *
        ((kempeComp E σ u₀ c₀).ncard : ℝ) :=
        mul_le_mul_of_nonneg_left hham (l49_ratio_nonneg hρ _)
    _ = ρ (kempeComp E σ u₀ c₀).ncard := div_mul_cancel₀ _ hs0

/-- A row of the flip kernel is a uniform mixture over proposals of two-point laws. -/
theorem l49_flip_eq (ρ : ℕ → ℝ) (E : SimpleGraph W) (L : W → Set (Fin q)) (X : W → Fin q)
    (hW : Fintype.card W ≠ 0) :
    flipKernel ρ E L X = fun Y => ∑ i : W × Fin q, (1 / ((Fintype.card W : ℝ) * q)) *
      l49_two (acceptProb ρ E L X i.1 i.2) (kempeSwap E X i.1 i.2) X Y := by
  funext Y
  simp only [flipKernel, if_neg hW, l49_two, Fintype.sum_prod_type, Finset.mul_sum]

theorem l49_flip_dist {ρ : ℕ → ℝ} (hq : 0 < q) (hρ : IsProfile ρ) (E : SimpleGraph W)
    (L : W → Set (Fin q)) (X : W → Fin q) : IsDist (flipKernel ρ E L X) := by
  by_cases hW : Fintype.card W = 0
  · refine ⟨fun Y => ?_, ?_⟩
    · simp only [flipKernel, if_pos hW]; split_ifs <;> norm_num
    · simp [flipKernel, hW]
  · rw [l49_flip_eq ρ E L X hW]
    have hmq : (0 : ℝ) < (Fintype.card W : ℝ) * q := by
      have h1 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Nat.pos_of_ne_zero hW
      have h2 : (0 : ℝ) < q := by exact_mod_cast hq
      positivity
    apply l49_mix_dist
    · intro i; positivity
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
    · intro i
      exact l49_two_dist (l49_acc_nonneg hρ _ _ _ _ _) (l49_acc_le_one hρ _ _ _ _ _) _ _

theorem l49_count (S : Set W) (g : W → Fin q) (r : ℝ) :
    ∑ i : W × Fin q, (if i.1 ∈ S ∧ i.2 = g i.1 then r else 0) = (S.ncard : ℝ) * r := by
  simp only [Fintype.sum_prod_type]
  have h : ∀ u : W, (∑ c : Fin q, if u ∈ S ∧ c = g u then r else 0) = if u ∈ S then r else 0 := by
    intro u
    by_cases hu : u ∈ S
    · simp [hu]
    · simp [hu]
  simp only [h]
  have hS : ((Finset.univ.filter (fun u => u ∈ S)) : Set W) = S := by ext u; simp
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_coe_finset, hS]

/-- **Hard list deletion** (second clause of Lemma 4.9). -/
theorem l49_part2 (q : ℕ) (hq : 0 < q) {W : Type*} [Fintype W] (m : ℕ)
    (hm : Fintype.card W = m) (hm1 : 1 ≤ m) (E : SimpleGraph W) (ρ : ℕ → ℝ) (hρ : IsProfile ρ)
    (R : ℝ) (hR : ∀ s : ℕ, 1 ≤ s → (s : ℝ) * ρ s ≤ R) (L : W → Set (Fin q)) (u₀ : W)
    (c₀ : Fin q) (σ : W → Fin q) (hσ : IsFeasible E (Function.update L u₀ (L u₀ \ {c₀})) σ) :
    MarkovMixing.transportDist (fun X Y => ham X Y) (flipKernel ρ E L σ)
        (flipKernel ρ E (Function.update L u₀ (L u₀ \ {c₀})) σ) ≤ R / ((m : ℝ) * q) := by
  have hW : Fintype.card W ≠ 0 := by omega
  have hσ0 : σ u₀ ≠ c₀ := by
    have := hσ.2 u₀
    rw [Function.update_self] at this
    exact this.2
  have hmq : (0 : ℝ) < (Fintype.card W : ℝ) * q := by
    have h1 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Nat.pos_of_ne_zero hW
    have h2 : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have hS1 := l49_comp_card_pos E σ u₀ c₀
  rw [l49_flip_eq ρ E L σ hW, l49_flip_eq ρ E _ σ hW]
  have hw0 : (0 : ℝ) ≤ 1 / ((Fintype.card W : ℝ) * q) := by positivity
  have hw1 : ∑ _i : W × Fin q, (1 / ((Fintype.card W : ℝ) * q)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  refine (l49_W_mix (fun a b => l49_ham_nonneg a b) (fun _ => hw0) hw1
    (fun i => l49_two_dist (l49_acc_nonneg hρ _ _ _ _ _) (l49_acc_le_one hρ _ _ _ _ _) _ _)
    (fun i => l49_two_dist (l49_acc_nonneg hρ _ _ _ _ _) (l49_acc_le_one hρ _ _ _ _ _) _ _)).trans
    ?_
  calc ∑ i : W × Fin q, 1 / ((Fintype.card W : ℝ) * q) *
        transportDist (fun X Y => ham X Y)
          (l49_two (acceptProb ρ E L σ i.1 i.2) (kempeSwap E σ i.1 i.2) σ)
          (l49_two (acceptProb ρ E (Function.update L u₀ (L u₀ \ {c₀})) σ i.1 i.2)
            (kempeSwap E σ i.1 i.2) σ)
      ≤ ∑ i : W × Fin q, 1 / ((Fintype.card W : ℝ) * q) *
          (if i.1 ∈ kempeComp E σ u₀ c₀ ∧ i.2 = (if σ i.1 = σ u₀ then c₀ else σ u₀) then
            ρ (kempeComp E σ u₀ c₀).ncard else 0) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ hw0
        refine (l49_W_two (fun a b => l49_ham_nonneg a b) (l49_acc_nonneg hρ _ _ _ _ _)
          (l49_acc_mono hρ E (l49_update_sub L u₀ c₀) σ i.1 i.2)
          (l49_acc_le_one hρ _ _ _ _ _) _ _ (l49_ham_self _) (l49_ham_self _)).trans ?_
        exact l49_key hρ E L u₀ c₀ σ hσ0 i.1 i.2
    _ = 1 / ((Fintype.card W : ℝ) * q) *
          (((kempeComp E σ u₀ c₀).ncard : ℝ) * ρ (kempeComp E σ u₀ c₀).ncard) := by
        rw [← Finset.mul_sum,
          l49_count (kempeComp E σ u₀ c₀) (fun v => if σ v = σ u₀ then c₀ else σ u₀)]
    _ ≤ 1 / ((Fintype.card W : ℝ) * q) * R := mul_le_mul_of_nonneg_left (hR _ hS1) hw0
    _ = R / ((m : ℝ) * q) := by rw [hm]; ring

end l49_flip


/-! ## The activation law and the soft kernel -/

section l49_act

variable {W : Type*} [Fintype W] {q : ℕ}

theorem l49_act_nonneg {ι : Type*} [Fintype ι] (E : SimpleGraph W) (lab : ι → W × Fin q)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (X : W → Fin q) (A : Finset (Sym2 W) × Finset ι) :
    0 ≤ actProb E lab x X A := by
  unfold actProb
  split_ifs
  · exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hx0 _)
  · exact le_refl 0

theorem l49_act_factor {ι : Type*} [Fintype ι] (E : SimpleGraph W) (lab : ι → W × Fin q)
    (x : ℝ) (X : W → Fin q) (AE : Finset (Sym2 W)) (AL : Finset ι) :
    actProb E lab x X (AE, AL) =
      (if AE ⊆ satEdges E X then (1 - x) ^ AE.card * x ^ ((satEdges E X).card - AE.card)
        else 0) *
      (if AL ⊆ satLabels lab X then (1 - x) ^ AL.card * x ^ ((satLabels lab X).card - AL.card)
        else 0) := by
  unfold actProb
  by_cases h1 : AE ⊆ satEdges E X <;> by_cases h2 : AL ⊆ satLabels lab X <;>
    simp [h1, h2, pow_add]; ring

theorem l49_sum_sub {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (a b : ℝ) :
    ∑ T : Finset α, (if T ⊆ S then a ^ T.card * b ^ (S.card - T.card) else 0) =
      (a + b) ^ S.card := by
  rw [← Finset.sum_pow_mul_eq_add_pow, ← Finset.sum_filter]
  congr 1
  ext T
  simp

theorem l49_act_sum {ι : Type*} [Fintype ι] (E : SimpleGraph W) (lab : ι → W × Fin q)
    (x : ℝ) (X : W → Fin q) :
    ∑ A : Finset (Sym2 W) × Finset ι, actProb E lab x X A = 1 := by
  simp only [Fintype.sum_prod_type, l49_act_factor, ← Finset.mul_sum, ← Finset.sum_mul,
    l49_sum_sub]
  simp

theorem l49_soft_dist {ι : Type*} [Fintype ι] {ρ : ℕ → ℝ} (hq : 0 < q) (hρ : IsProfile ρ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (E : SimpleGraph W) (lab : ι → W × Fin q)
    (X : W → Fin q) : IsDist (softKernel ρ x E lab X) :=
  l49_mix_dist (w := actProb E lab x X) (l49_act_nonneg E lab hx0 hx1 X) (l49_act_sum E lab x X)
    (fun _ => l49_flip_dist hq hρ _ _ X)

theorem l49_act_ne_zero {ι : Type*} [Fintype ι] {E : SimpleGraph W} {lab : ι → W × Fin q}
    {x : ℝ} {X : W → Fin q} {A : Finset (Sym2 W) × Finset ι} (h : actProb E lab x X A ≠ 0) :
    A.1 ⊆ satEdges E X ∧ A.2 ⊆ satLabels lab X := by
  unfold actProb at h
  split_ifs at h with hh
  · exact hh
  · exact absurd rfl h

theorem l49_feasible_active {ι : Type*} [Fintype ι] {E : SimpleGraph W} {lab : ι → W × Fin q}
    {σ : W → Fin q} {AE : Finset (Sym2 W)} {AL : Finset ι} (hAE : AE ⊆ satEdges E σ)
    (hAL : AL ⊆ satLabels lab σ) : IsFeasible (activeGraph E AE) (activeList lab AL) σ := by
  refine ⟨fun u v huv => ?_, fun u => ?_⟩
  · have h1 : s(u, v) ∈ AE := by
      simp only [activeGraph, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj] at huv
      exact_mod_cast huv.2.1
    have h2 := hAE h1
    simp only [satEdges, Finset.mem_filter, Sym2.map_mk, Sym2.mk_isDiag_iff] at h2
    exact h2.2
  · simp only [activeList, Set.mem_ofPred_eq]
    intro i hi heq
    have := hAL hi
    simp [satLabels, heq] at this

theorem l49_feasible_update {E : SimpleGraph W} {L : W → Set (Fin q)} {σ : W → Fin q}
    (h : IsFeasible E L σ) {u₀ : W} {c₀ : Fin q} (hs : σ u₀ ≠ c₀) :
    IsFeasible E (Function.update L u₀ (L u₀ \ {c₀})) σ := by
  refine ⟨h.1, fun u => ?_⟩
  by_cases hu : u = u₀
  · subst hu; rw [Function.update_self]; exact ⟨h.2 u, hs⟩
  · rw [Function.update_of_ne hu]; exact h.2 u

/-! ### One extra label -/

variable {ι : Type*} [Fintype ι]

/-- `Finset ι × Bool ≃ Finset (Option ι)`: a subset of `Option ι` is a subset of `ι`
together with the information whether `none` belongs to it. -/
noncomputable def l49_optEquiv (ι : Type*) : Finset ι × Bool ≃ Finset (Option ι) where
  toFun p := if p.2 then Finset.insertNone p.1 else p.1.map Function.Embedding.some
  invFun t := (Finset.eraseNone t, decide (none ∈ t))
  left_inv p := by
    rcases p with ⟨s, b⟩
    cases b
    · simp
    · simp only [if_true]
      refine Prod.ext ?_ ?_
      · ext a; simp
      · simp
  right_inv t := by
    by_cases h : none ∈ t
    · simp only [h, decide_true, if_true]
      ext o
      cases o <;> simp [h]
    · simp only [h, decide_false]
      ext o
      cases o <;> simp [h]

theorem l49_sum_finset_option (f : Finset (Option ι) → ℝ) :
    ∑ t, f t = ∑ s : Finset ι,
      (f (s.map Function.Embedding.some) + f (Finset.insertNone s)) := by
  rw [← (l49_optEquiv ι).sum_comp, Fintype.sum_prod_type]
  simp [l49_optEquiv, add_comm]

theorem l49_card_satLabels_opt (lab : ι → W × Fin q) (u₀ : W) (c₀ : Fin q) (X : W → Fin q) :
    (satLabels (fun o : Option ι => o.elim (u₀, c₀) lab) X).card =
      (satLabels lab X).card + (if X u₀ ≠ c₀ then 1 else 0) := by
  unfold satLabels
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_option, add_comm]
  congr 1

theorem l49_act_some (E : SimpleGraph W) (lab : ι → W × Fin q) (x : ℝ) (u₀ : W) (c₀ : Fin q)
    (X : W → Fin q) (AE : Finset (Sym2 W)) (AL : Finset ι) :
    actProb E (fun o : Option ι => o.elim (u₀, c₀) lab) x X
        (AE, AL.map Function.Embedding.some) =
      actProb E lab x X (AE, AL) * (if X u₀ ≠ c₀ then x else 1) := by
  rw [l49_act_factor, l49_act_factor]
  have hsub : AL.map Function.Embedding.some ⊆
      satLabels (fun o : Option ι => o.elim (u₀, c₀) lab) X ↔ AL ⊆ satLabels lab X := by
    simp [Finset.subset_iff, satLabels]
  rw [l49_card_satLabels_opt, Finset.card_map]
  by_cases h2 : AL ⊆ satLabels lab X
  · rw [if_pos (hsub.mpr h2), if_pos h2]
    have hle := Finset.card_le_card h2
    by_cases hX : X u₀ ≠ c₀
    · rw [if_pos hX, if_pos hX,
        show (satLabels lab X).card + 1 - AL.card = (satLabels lab X).card - AL.card + 1 by
          omega, pow_succ]
      ring
    · rw [if_neg hX, if_neg hX, add_zero]; ring
  · rw [if_neg (fun h => h2 (hsub.mp h)), if_neg h2]; ring

theorem l49_act_none (E : SimpleGraph W) (lab : ι → W × Fin q) (x : ℝ) (u₀ : W) (c₀ : Fin q)
    (X : W → Fin q) (AE : Finset (Sym2 W)) (AL : Finset ι) :
    actProb E (fun o : Option ι => o.elim (u₀, c₀) lab) x X (AE, Finset.insertNone AL) =
      actProb E lab x X (AE, AL) * (if X u₀ ≠ c₀ then 1 - x else 0) := by
  rw [l49_act_factor, l49_act_factor]
  have hsub : Finset.insertNone AL ⊆ satLabels (fun o : Option ι => o.elim (u₀, c₀) lab) X ↔
      X u₀ ≠ c₀ ∧ AL ⊆ satLabels lab X := by
    rw [Finset.subset_iff, Finset.forall_mem_insertNone]
    simp [Finset.subset_iff, satLabels]
  rw [l49_card_satLabels_opt, Finset.card_insertNone]
  by_cases hX : X u₀ ≠ c₀
  · by_cases h2 : AL ⊆ satLabels lab X
    · rw [if_pos (hsub.mpr ⟨hX, h2⟩), if_pos h2, if_pos hX, if_pos hX,
        show (satLabels lab X).card + 1 - (AL.card + 1) = (satLabels lab X).card - AL.card by
          omega, pow_succ]
      ring
    · rw [if_neg (fun h => h2 (hsub.mp h).2), if_neg h2]; ring
  · rw [if_neg (fun h => hX (hsub.mp h).1), if_neg hX]; ring

theorem l49_activeList_some (lab : ι → W × Fin q) (u₀ : W) (c₀ : Fin q) (AL : Finset ι) :
    activeList (fun o : Option ι => o.elim (u₀, c₀) lab) (AL.map Function.Embedding.some) =
      activeList lab AL := by
  funext u
  ext c
  simp [activeList]

theorem l49_activeList_none (lab : ι → W × Fin q) (u₀ : W) (c₀ : Fin q) (AL : Finset ι) :
    activeList (fun o : Option ι => o.elim (u₀, c₀) lab) (Finset.insertNone AL) =
      Function.update (activeList lab AL) u₀ (activeList lab AL u₀ \ {c₀}) := by
  funext u
  ext c
  by_cases hu : u = u₀
  · subst hu
    rw [Function.update_self]
    simp only [activeList, Set.mem_ofPred_eq, Finset.forall_mem_insertNone, Option.elim,
      Set.mem_sdiff, Set.mem_singleton_iff, ne_eq, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 h.symm⟩
    · rintro ⟨h2, h1⟩; exact ⟨fun h => h1 h.symm, h2⟩
  · rw [Function.update_of_ne hu]
    simp only [activeList, Set.mem_ofPred_eq, Finset.forall_mem_insertNone, Option.elim,
      ne_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h2⟩; exact h2
    · intro h2; exact ⟨fun h => hu h.1.symm, h2⟩

/-- The plus kernel as a mixture over the minus activations. -/
theorem l49_soft_option (ρ : ℕ → ℝ) (x : ℝ) (E : SimpleGraph W) (lab : ι → W × Fin q)
    (u₀ : W) (c₀ : Fin q) (σ : W → Fin q) :
    softKernel ρ x E (fun o : Option ι => o.elim (u₀, c₀) lab) σ = fun Y =>
      ∑ A : Finset (Sym2 W) × Finset ι, actProb E lab x σ A *
        ((if σ u₀ ≠ c₀ then x else 1) *
            flipKernel ρ (activeGraph E A.1) (activeList lab A.2) σ Y +
          (1 - if σ u₀ ≠ c₀ then x else 1) *
            flipKernel ρ (activeGraph E A.1)
              (Function.update (activeList lab A.2) u₀ (activeList lab A.2 u₀ \ {c₀})) σ Y) := by
  funext Y
  simp only [softKernel, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun AE _ => ?_
  simp only [l49_sum_finset_option]
  refine Finset.sum_congr rfl fun AL _ => ?_
  rw [l49_act_some, l49_act_none, l49_activeList_some, l49_activeList_none]
  by_cases h : σ u₀ ≠ c₀
  · simp only [if_pos h]; ring
  · simp only [if_neg h]; ring

end l49_act

/-- **One extra labeled free–pinned edge** (first clause of Lemma 4.9). -/
theorem l49_part1 (q : ℕ) (hq : 0 < q) {W : Type*} [Fintype W] (m : ℕ)
    (hm : Fintype.card W = m) (hm1 : 1 ≤ m) (E : SimpleGraph W) {ι : Type*} [Fintype ι]
    (lab : ι → W × Fin q) (ρ : ℕ → ℝ) (hρ : IsProfile ρ) (R : ℝ)
    (hR : ∀ s : ℕ, 1 ≤ s → (s : ℝ) * ρ s ≤ R) (e : W × Fin q) (x : ℝ)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (σ : W → Fin q) :
    MarkovMixing.transportDist (fun X Y => ham X Y) (softKernel ρ x E lab σ)
        (softKernel ρ x E (fun o : Option ι => o.elim e lab) σ) ≤
      (1 - x) * R / ((m : ℝ) * q) := by
  obtain ⟨u₀, c₀⟩ := e
  obtain ⟨hx0, hx1⟩ := hx
  have hR0 : 0 ≤ R := le_trans (by simpa using (hρ 1 le_rfl).1) (hR 1 le_rfl)
  have hmq : (0 : ℝ) < (m : ℝ) * q := by
    have h1 : (0 : ℝ) < m := by exact_mod_cast hm1
    have h2 : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have hB : 0 ≤ (1 - x) * R / ((m : ℝ) * q) :=
    div_nonneg (mul_nonneg (by linarith) hR0) hmq.le
  rw [l49_soft_option]
  have hK : softKernel ρ x E lab σ = fun Y => ∑ A : Finset (Sym2 W) × Finset ι,
      actProb E lab x σ A * flipKernel ρ (activeGraph E A.1) (activeList lab A.2) σ Y := rfl
  rw [hK]
  set t : ℝ := if σ u₀ ≠ c₀ then x else 1 with ht
  have ht0 : 0 ≤ t := by rw [ht]; split_ifs <;> linarith
  have ht1 : t ≤ 1 := by rw [ht]; split_ifs <;> linarith
  have hc0 : ∀ a b : W → Fin q, 0 ≤ (fun X Y => ham X Y) a b := fun a b => l49_ham_nonneg a b
  refine (l49_W_mix hc0 (w := actProb E lab x σ) (l49_act_nonneg E lab hx0.le hx1 σ)
    (l49_act_sum E lab x σ) (fun A => l49_flip_dist hq hρ _ _ σ)
    (fun A => l49_mix_dist (w := fun b : Bool => if b then t else 1 - t)
      (fun b => by cases b <;> simp <;> linarith) (by simp)
      (μ := fun b => if b then flipKernel ρ (activeGraph E A.1) (activeList lab A.2) σ else
        flipKernel ρ (activeGraph E A.1)
          (Function.update (activeList lab A.2) u₀ (activeList lab A.2 u₀ \ {c₀})) σ)
      (fun b => by cases b <;> simpa using l49_flip_dist hq hρ _ _ σ) |>
      fun h => by simpa [Fintype.sum_bool, add_comm] using h)).trans ?_
  calc ∑ A : Finset (Sym2 W) × Finset ι, actProb E lab x σ A *
        transportDist (fun X Y => ham X Y)
          (flipKernel ρ (activeGraph E A.1) (activeList lab A.2) σ)
          (fun Y => t * flipKernel ρ (activeGraph E A.1) (activeList lab A.2) σ Y +
            (1 - t) * flipKernel ρ (activeGraph E A.1)
              (Function.update (activeList lab A.2) u₀ (activeList lab A.2 u₀ \ {c₀})) σ Y)
      ≤ ∑ A : Finset (Sym2 W) × Finset ι, actProb E lab x σ A *
          ((1 - x) * R / ((m : ℝ) * q)) := by
        apply Finset.sum_le_sum
        intro A _
        by_cases ha : actProb E lab x σ A = 0
        · simp [ha]
        apply mul_le_mul_of_nonneg_left _ (l49_act_nonneg E lab hx0.le hx1 σ A)
        have hΦ := l49_flip_dist hq hρ (activeGraph E A.1) (activeList lab A.2) σ
        have hΦ' := l49_flip_dist hq hρ (activeGraph E A.1)
          (Function.update (activeList lab A.2) u₀ (activeList lab A.2 u₀ \ {c₀})) σ
        have h1 := l49_W_mix2 hc0 ht0 ht1 hΦ hΦ hΦ hΦ'
        rw [show (fun y => t * flipKernel ρ (activeGraph E A.1) (activeList lab A.2) σ y +
            (1 - t) * flipKernel ρ (activeGraph E A.1) (activeList lab A.2) σ y) =
            flipKernel ρ (activeGraph E A.1) (activeList lab A.2) σ from by funext y; ring,
          l49_W_self hc0 (fun a => l49_ham_self a) hΦ, mul_zero, zero_add] at h1
        refine h1.trans ?_
        by_cases hs : σ u₀ ≠ c₀
        · have ht' : t = x := by rw [ht, if_pos hs]
          rw [ht']
          obtain ⟨hAE, hAL⟩ := l49_act_ne_zero ha
          have hfeas := l49_feasible_update (l49_feasible_active hAE hAL) hs
          have h2 := l49_part2 q hq m hm hm1 (activeGraph E A.1) ρ hρ R hR (activeList lab A.2)
            u₀ c₀ σ hfeas
          calc (1 - x) * transportDist (fun X Y => ham X Y)
                (flipKernel ρ (activeGraph E A.1) (activeList lab A.2) σ)
                (flipKernel ρ (activeGraph E A.1)
                  (Function.update (activeList lab A.2) u₀ (activeList lab A.2 u₀ \ {c₀})) σ)
              ≤ (1 - x) * (R / ((m : ℝ) * q)) := mul_le_mul_of_nonneg_left h2 (by linarith)
            _ = (1 - x) * R / ((m : ℝ) * q) := by ring
        · have ht' : t = 1 := by rw [ht, if_neg hs]
          rw [ht', sub_self, zero_mul]
          exact hB
    _ = (1 - x) * R / ((m : ℝ) * q) := by
        rw [← Finset.sum_mul, l49_act_sum, one_mul]


/-! ## Several extra labels and several deleted colors -/

section l49_many

variable {W : Type*} [Fintype W] {q : ℕ}

theorem l49_satLabels_map {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (lab : ι → W × Fin q) (X : W → Fin q) :
    (satLabels (lab ∘ e) X).map e.toEmbedding = satLabels lab X := by
  ext j
  simp only [satLabels, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.comp, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hj; exact ⟨e.symm j, by simpa using hj, by simp⟩

/-- The soft kernel does not depend on how the labels are indexed. -/
theorem l49_soft_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (ρ : ℕ → ℝ)
    (x : ℝ) (E : SimpleGraph W) (lab : ι → W × Fin q) :
    softKernel ρ x E (lab ∘ e) = softKernel ρ x E lab := by
  funext X Y
  simp only [softKernel]
  rw [← (Equiv.prodCongr (Equiv.refl (Finset (Sym2 W))) (Equiv.finsetCongr e)).sum_comp]
  refine Fintype.sum_congr _ _ fun A => ?_
  obtain ⟨AE, AL⟩ := A
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.finsetCongr_apply]
  congr 1
  · rw [l49_act_factor, l49_act_factor]
    congr 1
    have hS := l49_satLabels_map e lab X
    by_cases h : AL ⊆ satLabels (lab ∘ e) X
    · rw [if_pos h, if_pos (by rw [← hS]; exact Finset.map_subset_map.mpr h), ← hS,
        Finset.card_map, Finset.card_map]
    · rw [if_neg h, if_neg (by rw [← hS, Finset.map_subset_map]; exact h)]
  · congr 1
    funext u
    ext c
    simp only [activeList, Set.mem_ofPred_eq]
    constructor
    · intro h j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact h i hi
    · intro h i hi
      exact h (e i) (Finset.mem_map_of_mem _ hi)

/-- `Option (ι ⊕ α) ≃ ι ⊕ Option α`. -/
def l49_optSumEquiv (ι α : Type*) : Option (ι ⊕ α) ≃ ι ⊕ Option α where
  toFun o := Option.elim o (Sum.inr none) (Sum.elim Sum.inl (fun a => Sum.inr (some a)))
  invFun s := Sum.elim (fun i => some (Sum.inl i))
    (fun o => Option.elim o none (fun a => some (Sum.inr a))) s
  left_inv o := by rcases o with _ | (i | a) <;> rfl
  right_inv s := by rcases s with i | (_ | a) <;> rfl

end l49_many

/-- **Several extra labels** (third clause of Lemma 4.9), with `|κ|` in place of `k`. -/
theorem l49_part3 (q : ℕ) (hq : 0 < q) {W : Type*} [Fintype W] (m : ℕ)
    (hm : Fintype.card W = m) (hm1 : 1 ≤ m) (E : SimpleGraph W) {ι : Type*} [Fintype ι]
    (lab : ι → W × Fin q) (ρ : ℕ → ℝ) (hρ : IsProfile ρ) (R : ℝ)
    (hR : ∀ s : ℕ, 1 ≤ s → (s : ℝ) * ρ s ≤ R) (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (σ : W → Fin q) (κ : Type) [Fintype κ] (extra : κ → W × Fin q) :
    MarkovMixing.transportDist (fun X Y => ham X Y) (softKernel ρ x E lab σ)
        (softKernel ρ x E (Sum.elim lab extra) σ) ≤
      (Fintype.card κ : ℝ) * ((1 - x) * R / ((m : ℝ) * q)) := by
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : x ≤ 1 := hx.2
  have hc0 : ∀ a b : W → Fin q, 0 ≤ (fun X Y => ham X Y) a b := fun a b => l49_ham_nonneg a b
  have hct : ∀ a b c : W → Fin q, (fun X Y => ham X Y) a c ≤
      (fun X Y => ham X Y) a b + (fun X Y => ham X Y) b c := fun a b c => l49_ham_tri a b c
  revert extra
  refine Fintype.induction_empty_option (P := fun (κ : Type) [Fintype κ] => ∀ extra : κ → W × Fin q,
    MarkovMixing.transportDist (fun X Y => ham X Y) (softKernel ρ x E lab σ)
        (softKernel ρ x E (Sum.elim lab extra) σ) ≤
      (Fintype.card κ : ℝ) * ((1 - x) * R / ((m : ℝ) * q))) ?_ ?_ ?_ κ
  · intro α β _ e ih extra
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have h := ih (extra ∘ e)
    have hfun : Sum.elim lab (extra ∘ e) = Sum.elim lab extra ∘ (Equiv.sumCongr (Equiv.refl ι) e) := by
      funext s; cases s <;> rfl
    rw [hfun, l49_soft_reindex] at h
    rwa [Fintype.card_congr e] at h
  · intro extra
    have hfun : Sum.elim lab extra = lab ∘ (Equiv.sumEmpty ι PEmpty) := by
      funext s
      cases s with
      | inl i => rfl
      | inr k => exact k.elim
    rw [hfun, l49_soft_reindex, l49_W_self hc0 (fun a => l49_ham_self a)
      (l49_soft_dist hq hρ hx0 hx1 E lab σ)]
    simp
  · intro α _ ih extra
    have h1 := ih (extra ∘ some)
    have h2 := l49_part1 q hq m hm hm1 E (Sum.elim lab (extra ∘ some)) ρ hρ R hR (extra none) x
      hx σ
    have hfun : (fun o : Option (ι ⊕ α) => o.elim (extra none) (Sum.elim lab (extra ∘ some))) =
        Sum.elim lab extra ∘ (l49_optSumEquiv ι α) := by
      funext o
      rcases o with _ | (i | a) <;> rfl
    rw [hfun, l49_soft_reindex] at h2
    calc MarkovMixing.transportDist (fun X Y => ham X Y) (softKernel ρ x E lab σ)
          (softKernel ρ x E (Sum.elim lab extra) σ)
        ≤ MarkovMixing.transportDist (fun X Y => ham X Y) (softKernel ρ x E lab σ)
            (softKernel ρ x E (Sum.elim lab (extra ∘ some)) σ) +
          MarkovMixing.transportDist (fun X Y => ham X Y)
            (softKernel ρ x E (Sum.elim lab (extra ∘ some)) σ)
            (softKernel ρ x E (Sum.elim lab extra) σ) :=
          l49_W_triangle hc0 hct (l49_soft_dist hq hρ hx0 hx1 E _ σ)
            (l49_soft_dist hq hρ hx0 hx1 E _ σ) (l49_soft_dist hq hρ hx0 hx1 E _ σ)
      _ ≤ (Fintype.card α : ℝ) * ((1 - x) * R / ((m : ℝ) * q)) +
            (1 - x) * R / ((m : ℝ) * q) := add_le_add h1 h2
      _ = (Fintype.card (Option α) : ℝ) * ((1 - x) * R / ((m : ℝ) * q)) := by
          rw [Fintype.card_option]; push_cast; ring

/-- **Several deleted colors** (fourth clause of Lemma 4.9). -/
theorem l49_part4 (q : ℕ) (hq : 0 < q) {W : Type*} [Fintype W] (m : ℕ)
    (hm : Fintype.card W = m) (hm1 : 1 ≤ m) (E : SimpleGraph W) (ρ : ℕ → ℝ) (hρ : IsProfile ρ)
    (R : ℝ) (hR : ∀ s : ℕ, 1 ≤ s → (s : ℝ) * ρ s ≤ R) :
    ∀ (k : ℕ) (L L' : W → Set (Fin q)), (∀ u, L' u ⊆ L u) →
      ∑ u, (L u \ L' u).ncard = k → ∀ σ : W → Fin q, IsFeasible E L' σ →
      MarkovMixing.transportDist (fun X Y => ham X Y) (flipKernel ρ E L σ)
          (flipKernel ρ E L' σ) ≤ k * (R / ((m : ℝ) * q)) := by
  have hc0 : ∀ a b : W → Fin q, 0 ≤ (fun X Y => ham X Y) a b := fun a b => l49_ham_nonneg a b
  have hct : ∀ a b c : W → Fin q, (fun X Y => ham X Y) a c ≤
      (fun X Y => ham X Y) a b + (fun X Y => ham X Y) b c := fun a b c => l49_ham_tri a b c
  intro k
  induction k with
  | zero =>
    intro L L' hsub hsum σ _
    have hL : L = L' := by
      funext u
      have h0 : (L u \ L' u).ncard = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum) u (Finset.mem_univ _)
      have hemp : L u \ L' u = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
      exact Set.Subset.antisymm (Set.sdiff_eq_empty.mp hemp) (hsub u)
    subst hL
    rw [l49_W_self hc0 (fun a => l49_ham_self a) (l49_flip_dist hq hρ E L σ)]
    simp
  | succ k ih =>
    intro L L' hsub hsum σ hσ
    obtain ⟨u₀, hu₀⟩ : ∃ u₀, (L u₀ \ L' u₀).ncard ≠ 0 := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero (fun u _ => h u)] at hsum
      omega
    obtain ⟨c₀, hc₀⟩ := Set.nonempty_of_ncard_ne_zero hu₀
    have hsub₁ : ∀ u, L' u ⊆ Function.update L u₀ (L u₀ \ {c₀}) u := by
      intro u
      by_cases hu : u = u₀
      · subst hu
        rw [Function.update_self]
        intro c hc
        refine ⟨hsub _ hc, fun h => hc₀.2 ?_⟩
        rw [Set.mem_singleton_iff] at h
        rw [← h]; exact hc
      · rw [Function.update_of_ne hu]; exact hsub u
    have hsum₁ : ∑ u, (Function.update L u₀ (L u₀ \ {c₀}) u \ L' u).ncard = k := by
      have hf : ∀ u ∈ Finset.univ.erase u₀,
          (Function.update L u₀ (L u₀ \ {c₀}) u \ L' u).ncard = (L u \ L' u).ncard := by
        intro u hu
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
      have h0 : (Function.update L u₀ (L u₀ \ {c₀}) u₀ \ L' u₀).ncard =
          (L u₀ \ L' u₀).ncard - 1 := by
        rw [Function.update_self, Set.sdiff_sdiff_comm]
        exact Set.ncard_sdiff_singleton_of_mem hc₀
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)] at hsum ⊢
      rw [h0, Finset.sum_congr rfl hf]
      omega
    have hσ₁ : IsFeasible E (Function.update L u₀ (L u₀ \ {c₀})) σ :=
      ⟨hσ.1, fun u => hsub₁ u (hσ.2 u)⟩
    have h1 := l49_part2 q hq m hm hm1 E ρ hρ R hR L u₀ c₀ σ hσ₁
    have h2 := ih _ L' hsub₁ hsum₁ σ hσ
    calc MarkovMixing.transportDist (fun X Y => ham X Y) (flipKernel ρ E L σ)
          (flipKernel ρ E L' σ)
        ≤ MarkovMixing.transportDist (fun X Y => ham X Y) (flipKernel ρ E L σ)
            (flipKernel ρ E (Function.update L u₀ (L u₀ \ {c₀})) σ) +
          MarkovMixing.transportDist (fun X Y => ham X Y)
            (flipKernel ρ E (Function.update L u₀ (L u₀ \ {c₀})) σ) (flipKernel ρ E L' σ) :=
          l49_W_triangle hc0 hct (l49_flip_dist hq hρ E _ σ) (l49_flip_dist hq hρ E _ σ)
            (l49_flip_dist hq hρ E _ σ)
      _ ≤ R / ((m : ℝ) * q) + k * (R / ((m : ℝ) * q)) := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * (R / ((m : ℝ) * q)) := by push_cast; ring

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q : ℕ) (hq : 0 < q) {W : Type*} [Fintype W] (m : ℕ)
    (hm : Fintype.card W = m) (hm1 : 1 ≤ m) (E : SimpleGraph W) {ι : Type*} [Fintype ι]
    (lab : ι → W × Fin q) (ρ : ℕ → ℝ) (hρ : IsProfile ρ) (R : ℝ)
    (hR : ∀ s : ℕ, 1 ≤ s → (s : ℝ) * ρ s ≤ R) :
    (∀ (e : W × Fin q) (x : ℝ), x ∈ Set.Ioc (0 : ℝ) 1 → ∀ σ : W → Fin q,
        MarkovMixing.transportDist (fun X Y => ham X Y) (softKernel ρ x E lab σ)
            (softKernel ρ x E (fun o : Option ι => o.elim e lab) σ) ≤
          (1 - x) * R / ((m : ℝ) * q)) ∧
      (∀ (L : W → Set (Fin q)) (u₀ : W) (c₀ : Fin q) (σ : W → Fin q),
        IsFeasible E (Function.update L u₀ (L u₀ \ {c₀})) σ →
        MarkovMixing.transportDist (fun X Y => ham X Y) (flipKernel ρ E L σ)
            (flipKernel ρ E (Function.update L u₀ (L u₀ \ {c₀})) σ) ≤
          R / ((m : ℝ) * q)) ∧
      (∀ (k : ℕ) (κ : Type) [Fintype κ], Fintype.card κ = k → ∀ (extra : κ → W × Fin q)
        (x : ℝ), x ∈ Set.Ioc (0 : ℝ) 1 → ∀ σ : W → Fin q,
        MarkovMixing.transportDist (fun X Y => ham X Y) (softKernel ρ x E lab σ)
            (softKernel ρ x E (Sum.elim lab extra) σ) ≤
          k * ((1 - x) * R / ((m : ℝ) * q))) ∧
      (∀ (k : ℕ) (L L' : W → Set (Fin q)), (∀ u, L' u ⊆ L u) →
        ∑ u, (L u \ L' u).ncard = k → ∀ σ : W → Fin q, IsFeasible E L' σ →
        MarkovMixing.transportDist (fun X Y => ham X Y) (flipKernel ρ E L σ)
            (flipKernel ρ E L' σ) ≤
          k * (R / ((m : ℝ) * q))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e x hx σ
    exact l49_part1 q hq m hm hm1 E lab ρ hρ R hR e x hx σ
  · intro L u₀ c₀ σ hσ
    exact l49_part2 q hq m hm hm1 E ρ hρ R hR L u₀ c₀ σ hσ
  · intro k κ _ hk extra x hx σ
    have h := l49_part3 q hq m hm hm1 E lab ρ hρ R hR x hx σ κ extra
    rwa [hk] at h
  · exact l49_part4 q hq m hm hm1 E ρ hρ R hR

