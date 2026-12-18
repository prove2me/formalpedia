-- Prove2me | solution 1 for ChoresWMMS.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:24:41.400817+00:00
-- url     : https://prove2.me/submissions/ec36b926-71fa-4a6f-8006-fd22d271f9d3

import Theorems.hex_f0.hex_5f.Thm_ChoresWMMS_lemma_2

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS

open Finset

namespace T4

/-- Sum over the items of the Theorem 4 instance, block by block. -/
theorem sum_items {k : ℕ} (F : T4Item k → ℝ) :
    ∑ x, F x = F (Sum.inl ()) + ∑ g : Fin (k - 1),
      ((∑ p : Fin ((2 ^ k) ^ (g.val + 1) / 2), F (Sum.inr ⟨g, Sum.inl p⟩)) +
        ∑ q : Fin ((2 ^ k) ^ (g.val + 1)), F (Sum.inr ⟨g, Sum.inr q⟩)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [Fintype.sum_sum_type]

theorem sum_agents {k : ℕ} (G : T4Agent k → ℝ) :
    ∑ a, G a = ∑ g : Fin k, ∑ j : Fin ((2 ^ k) ^ g.val), G ⟨g, j⟩ := by
  rw [Fintype.sum_sigma]

/-- The dual weight of a group `j`: `λ_1 = 2`, `λ_j = 2^{-(j-2)}`. -/
def lam (j : ℕ) : ℝ := if j = 1 then 2 else 1 / 2 ^ (j - 2)

/-- The per-item lower bound `c_x`. -/
def citem (k : ℕ) : T4Item k → ℝ
  | Sum.inl _ => 2
  | Sum.inr ⟨g, Sum.inl p⟩ => if p.val < tSize k (g.val + 2) then 2 / ((2 : ℝ) ^ k) ^ (g.val + 1)
      else 0
  | Sum.inr ⟨g, Sum.inr _⟩ => 1 / ((2 : ℝ) ^ k) ^ (g.val + 1)

theorem weight_succ (k g : ℕ) : weight k (g + 2) = 2 ^ g / ((2 : ℝ) ^ k) ^ (g + 1) := by
  unfold weight; simp

theorem lam_mul_two_pow (j g : ℕ) (hj : 1 ≤ j) (hjg : j ≤ g + 1) :
    2 ≤ lam j * 2 ^ g := by
  unfold lam
  split_ifs with h
  · subst h
    have : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
    linarith
  · have hj2 : 2 ≤ j := by omega
    have : (2 : ℝ) ^ g = 2 ^ (j - 2) * 2 ^ (g - (j - 2)) := by
      rw [← pow_add]; congr 1; omega
    rw [this, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    have h1 : 1 ≤ g - (j - 2) := by omega
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (g - (j - 2)) := pow_le_pow_right₀ (by norm_num) h1

theorem lam_nonneg (j : ℕ) : 0 ≤ lam j := by
  unfold lam; split_ifs <;> positivity

theorem weight_pos (k i : ℕ) : 0 < weight k i := by
  unfold weight; split_ifs <;> positivity

/-- Every agent who may hold item `x` in an allocation better than 2-WMMS pays, weighted by
`λ`, at least `c_x`. -/
theorem citem_le (k : ℕ) (a : T4Agent k) (x : T4Item k)
    (hx : cost k (agentGroup a) x < 2 * weight k (agentGroup a)) :
    citem k x ≤ lam (agentGroup a) * cost k (agentGroup a) x := by
  have hj1 : 1 ≤ agentGroup a := by unfold agentGroup; omega
  obtain ⟨j, hj⟩ : ∃ j, j = agentGroup a := ⟨_, rfl⟩
  rw [← hj] at hx hj1 ⊢
  rcases x with u | ⟨g, p | q⟩
  · simp only [cost] at hx ⊢
    simp only [citem]
    split_ifs at hx ⊢ with h
    · subst h; unfold lam; simp
    · linarith
  · simp only [cost] at hx ⊢
    simp only [citem]
    by_cases h1 : g.val + 2 < j
    · rw [if_pos h1] at hx; linarith
    by_cases h2 : g.val + 2 = j
    · subst h2
      rw [if_neg h1, if_pos rfl] at hx ⊢
      split_ifs at hx ⊢ with h3
      · linarith
      · simp
    · rw [if_neg h1, if_neg h2]
      have hjg : j ≤ g.val + 1 := by omega
      split_ifs with h3
      · rw [weight_succ]
        have key := lam_mul_two_pow j g.val hj1 hjg
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
        exact key
      · exact mul_nonneg (lam_nonneg _) (weight_pos _ _).le
  · simp only [cost] at hx ⊢
    simp only [citem]
    by_cases h1 : g.val + 2 < j
    · rw [if_pos h1] at hx; linarith
    by_cases h2 : g.val + 2 = j
    · subst h2
      rw [if_neg h1, if_pos rfl]
      rw [weight_succ]
      unfold lam
      rw [if_neg (by omega)]
      rw [show g.val + 2 - 2 = g.val by omega]
      apply le_of_eq
      field_simp
    · rw [if_neg h1, if_neg h2, weight_succ]
      have hjg : j ≤ g.val + 1 := by omega
      have key := lam_mul_two_pow j g.val hj1 hjg
      rw [div_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k,
        pow_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k) (g.val + 1)]

theorem sum_fin_lt (N n : ℕ) (h : n ≤ N) (x : ℝ) :
    (∑ e : Fin N, if e.val < n then x else 0) = n * x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then x else 0)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have h1 : (∑ i ∈ range n, if i < n then x else 0) = ∑ i ∈ range n, x := by
    apply Finset.sum_congr rfl; intro i hi; simp [Finset.mem_range.mp hi]
  have h2 : (∑ i ∈ range d, if n + i < n then x else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i _; simp
  rw [h1, h2]; simp

theorem four_le_pow (k : ℕ) (hk : 2 ≤ k) : 4 ≤ 2 ^ k := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

theorem four_mul_le_pow (k : ℕ) : 4 * (k - 1) ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k <;> simp
    · have : 4 ≤ 2 ^ k := four_le_pow k (by omega)
      rw [pow_succ]; omega

theorem blockSum_le (k : ℕ) (hk : 2 ≤ k) (g : ℕ) :
    2 * ∑ j ∈ Ico 1 (g + 2), blockSize k j ≤ 4 * (2 ^ k) ^ g := by
  induction g with
  | zero => simp [blockSize]
  | succ g ih =>
    rw [show g + 1 + 2 = (g + 2) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have hb : blockSize k (g + 2) = 3 * (2 ^ k) ^ (g + 1) / 2 := by
      unfold blockSize; simp
    rw [hb]
    have h1 : 2 * (3 * (2 ^ k) ^ (g + 1) / 2) ≤ 3 * (2 ^ k) ^ (g + 1) := Nat.mul_div_le _ _
    have h2 : 4 * (2 ^ k) ^ g ≤ (2 ^ k) ^ (g + 1) := by
      rw [pow_succ]; have := Nat.mul_le_mul_left ((2 ^ k) ^ g) (four_le_pow k hk); linarith
    rw [show g + 1 + 1 = g + 2 by ring] at *
    omega

theorem sum_lam_weight (k : ℕ) [NeZero k] :
    ∑ a : T4Agent k, lam (agentGroup a) * weight k (agentGroup a) = k + 1 := by
  rw [sum_agents]
  simp only [agentGroup, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩
  have : ∀ g : Fin k, (((2 ^ k) ^ g.val : ℕ) : ℝ) * (lam (g.val + 1) * weight k (g.val + 1)) =
      if g.val = 0 then 2 else 1 := by
    intro g
    unfold lam weight
    split_ifs with h1 h2 h3
    · simp [h2]
    · omega
    · omega
    · push_cast
      field_simp
  rw [Finset.sum_congr rfl (fun g _ => this g)]
  subst hk'
  rw [Fin.sum_univ_succ]
  simp
  ring

theorem cost_nonneg (k j : ℕ) (x : T4Item k) : 0 ≤ cost k j x := by
  have := weight_pos k j
  rcases x with u | ⟨g, p | q⟩ <;> simp only [cost] <;> split_ifs <;>
    first | positivity | (have := weight_pos k (g.val + 2); positivity)

theorem tSize_bound (k : ℕ) (hk : 2 ≤ k) (g : ℕ) :
    (2 ^ k) ^ (g + 1) ≤ 2 * tSize k (g + 2) + 4 * (2 ^ k) ^ g := by
  unfold tSize
  have hS := blockSum_le k hk g
  have hev : 2 * ((2 ^ k) ^ (g + 2 - 1) / 2) = (2 ^ k) ^ (g + 2 - 1) := by
    apply Nat.mul_div_cancel'
    apply Dvd.dvd.pow _ (by omega)
    exact dvd_pow_self 2 (by omega)
  rw [show g + 2 - 1 = g + 1 by omega] at hev ⊢
  omega

theorem block_term (k : ℕ) (hk : 2 ≤ k) (g : Fin (k - 1)) :
    2 - 4 / (2 : ℝ) ^ k ≤
      (∑ p : Fin ((2 ^ k) ^ (g.val + 1) / 2), citem k (Sum.inr ⟨g, Sum.inl p⟩)) +
        ∑ q : Fin ((2 ^ k) ^ (g.val + 1)), citem k (Sum.inr ⟨g, Sum.inr q⟩) := by
  simp only [citem]
  have hts : tSize k (g.val + 2) ≤ (2 ^ k) ^ (g.val + 1) / 2 := by
    unfold tSize
    rw [show g.val + 2 - 1 = g.val + 1 by omega]
    exact Nat.sub_le _ _
  rw [sum_fin_lt _ _ hts]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb := tSize_bound k hk g.val
  have hb' : ((2 ^ k) ^ (g.val + 1) : ℝ) ≤ 2 * (tSize k (g.val + 2) : ℝ) + 4 * (2 ^ k) ^ g.val := by
    exact_mod_cast hb
  have hD : (0 : ℝ) < (2 ^ k) ^ (g.val + 1) := by positivity
  push_cast
  rw [mul_one_div_cancel hD.ne']
  have : (4 : ℝ) / 2 ^ k = 4 * (2 ^ k) ^ g.val / (2 ^ k) ^ (g.val + 1) := by
    rw [pow_succ]; field_simp
  rw [this]
  have h2 : (tSize k (g.val + 2) : ℝ) * (2 / (2 ^ k) ^ (g.val + 1)) =
      2 * (tSize k (g.val + 2) : ℝ) / (2 ^ k) ^ (g.val + 1) := by ring
  rw [h2]
  have h3 : 1 - 4 * (2 ^ k : ℝ) ^ g.val / (2 ^ k) ^ (g.val + 1) ≤
      2 * (tSize k (g.val + 2) : ℝ) / (2 ^ k) ^ (g.val + 1) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hD]; linarith
  linarith

end T4

open T4 in
/-- The dual-weight argument: no allocation of the Theorem 4 instance is better than
`(2 − ϵ)`-WMMS, provided every WMMS equals the weight. -/
theorem t4_dual (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (k : ℕ) [NeZero k] (hk : 4 / ϵ ^ 2 < k)
    (hW : ∀ a, WMMS (thm4Instance k) a = (thm4Instance k).w a) :
    NoAllocationBetterThan (thm4Instance k) (2 - ϵ) := by
  intro A β hβ hA
  have hk5 : (4 : ℝ) < k := by
    have : 4 < 4 / ϵ ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  set I := thm4Instance k with hI
  have hcost : ∀ a, I.cost a (bundle A a) ≤ β * I.w a := fun a => by
    have := hA a; rwa [hW a] at this
  have hvn : ∀ a x, 0 ≤ I.v a x := fun a x => cost_nonneg k _ x
  -- each item is held by an agent paying less than twice her weight
  have hheld : ∀ x, citem k x ≤ lam (agentGroup (A x)) * I.v (A x) x := by
    intro x
    apply citem_le
    have h1 : I.v (A x) x ≤ I.cost (A x) (bundle A (A x)) := by
      unfold Instance.cost bundle
      apply Finset.single_le_sum (f := fun e => I.v (A x) e) (fun e _ => hvn _ e)
      simp
    have h2 := hcost (A x)
    have hw : 0 < I.w (A x) := weight_pos _ _
    show I.v (A x) x < 2 * I.w (A x)
    nlinarith
  have hsum1 : ∑ x, citem k x ≤ β * (k + 1) := by
    calc ∑ x, citem k x ≤ ∑ x, lam (agentGroup (A x)) * I.v (A x) x :=
          Finset.sum_le_sum (fun x _ => hheld x)
      _ = ∑ a, lam (agentGroup a) * I.cost a (bundle A a) := by
          unfold Instance.cost bundle
          rw [← Finset.sum_fiberwise_of_maps_to (g := A) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          simp only [Finset.mem_filter] at hx
          rw [hx.2]
      _ ≤ ∑ a, lam (agentGroup a) * (β * I.w a) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hcost a) (lam_nonneg _))
      _ = β * ∑ a : T4Agent k, lam (agentGroup a) * weight k (agentGroup a) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
          show lam (agentGroup a) * (β * weight k (agentGroup a)) = _
          ring
      _ = β * (k + 1) := by rw [sum_lam_weight]
  have hsum2 : (2 - ϵ) * (k + 1) ≤ ∑ x, citem k x := by
    rw [sum_items]
    have hT := Finset.sum_le_sum (fun g (_ : g ∈ (univ : Finset (Fin (k - 1)))) => block_term k hk2 g)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hT
    have hc : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc] at hT
    have h4 : (4 * (k - 1 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast four_mul_le_pow k
    rw [hc] at h4
    have hpow : (0 : ℝ) < 2 ^ k := by positivity
    have h5 : ((k : ℝ) - 1) * (4 / 2 ^ k) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hpow]; linarith
    have hεk : 4 < ϵ * k := by
      have h6 : 4 / ϵ < ϵ * k := by
        have : 4 / ϵ ^ 2 * ϵ < (k : ℝ) * ϵ := mul_lt_mul_of_pos_right hk hϵ0
        have e : 4 / ϵ ^ 2 * ϵ = 4 / ϵ := by field_simp
        linarith
      have h7 : 4 < 4 / ϵ := by rw [lt_div_iff₀ hϵ0]; linarith
      linarith
    have hcit : citem k (Sum.inl ()) = 2 := rfl
    rw [hcit]
    nlinarith
  have : β * (k + 1) < (2 - ϵ) * (k + 1) := by
    apply mul_lt_mul_of_pos_right hβ; positivity
  linarith

section Relabel

variable {N M N' M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
  [Fintype N'] [DecidableEq N'] [Nonempty N'] [Fintype M'] [DecidableEq M']

/-- Relabel agents by `σ`, items by `τ`, and scale all weights by `c`. -/
def relabel (I : Instance N M) (σ : N' ≃ N) (τ : M' ≃ M) (c : ℝ) : Instance N' M' :=
  ⟨fun a => c * I.w (σ a), fun a e => I.v (σ a) (τ e)⟩

/-- The allocation of `I` corresponding to an allocation of the relabelled instance. -/
def relAlloc (σ : N' ≃ N) (τ : M' ≃ M) (A' : M' → N') : M → N := fun e => σ (A' (τ.symm e))

theorem cost_relabel (I : Instance N M) (σ : N' ≃ N) (τ : M' ≃ M) (c : ℝ) (A' : M' → N')
    (a j : N') :
    (relabel I σ τ c).cost a (bundle A' j) = I.cost (σ a) (bundle (relAlloc σ τ A') (σ j)) := by
  unfold Instance.cost bundle relabel relAlloc
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp τ]
  apply Finset.sum_congr rfl
  intro e _
  simp [σ.injective.eq_iff]

theorem unfairness_relabel (I : Instance N M) (σ : N' ≃ N) (τ : M' ≃ M) (c : ℝ) (hc : 0 < c)
    (A' : M' → N') (a : N') :
    unfairness (relabel I σ τ c) a A' = unfairness I (σ a) (relAlloc σ τ A') / c := by
  unfold unfairness
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    rw [cost_relabel]
    show I.cost (σ a) (bundle (relAlloc σ τ A') (σ j)) / (c * I.w (σ j)) ≤ _
    rw [mul_comm c, ← div_div]
    apply div_le_div_of_nonneg_right _ hc.le
    exact Finset.le_sup' (fun j => I.cost (σ a) (bundle (relAlloc σ τ A') j) / I.w j)
      (Finset.mem_univ (σ j))
  · rw [div_le_iff₀ hc]
    apply Finset.sup'_le
    intro j _
    have h := Finset.le_sup' (fun j' => (relabel I σ τ c).cost a (bundle A' j') /
      (relabel I σ τ c).w j') (Finset.mem_univ (σ.symm j))
    beta_reduce at h
    rw [cost_relabel, Equiv.apply_symm_apply] at h
    show I.cost (σ a) (bundle (relAlloc σ τ A') j) / I.w j ≤ _ * c
    have hw : (relabel I σ τ c).w (σ.symm j) = c * I.w j := by
      show c * I.w (σ (σ.symm j)) = _; rw [Equiv.apply_symm_apply]
    rw [hw, mul_comm c, ← div_div, div_le_iff₀ hc] at h
    exact h

theorem relAlloc_surj (σ : N' ≃ N) (τ : M' ≃ M) (A : M → N) :
    relAlloc σ τ (fun e' => σ.symm (A (τ e'))) = A := by
  funext e; simp [relAlloc]

theorem wmms_relabel (I : Instance N M) (hI : I.Valid) (σ : N' ≃ N) (τ : M' ≃ M) (c : ℝ)
    (hc : 0 < c) (a : N') : WMMS (relabel I σ τ c) a = WMMS I (σ a) := by
  unfold WMMS
  show c * I.w (σ a) * _ = _
  have hinf : (univ : Finset (M' → N')).inf' univ_nonempty (fun A' => unfairness (relabel I σ τ c) a A')
      = (univ : Finset (M → N)).inf' univ_nonempty (fun A => unfairness I (σ a) A) / c := by
    apply le_antisymm
    · obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
        (fun A => unfairness I (σ a) A)
      rw [hA]
      have := Finset.inf'_le (fun A' => unfairness (relabel I σ τ c) a A')
        (Finset.mem_univ (fun e' => σ.symm (A (τ e'))))
      beta_reduce at this
      rw [unfairness_relabel I σ τ c hc, relAlloc_surj] at this
      exact this
    · apply Finset.le_inf'
      intro A' _
      rw [unfairness_relabel I σ τ c hc]
      apply div_le_div_of_nonneg_right _ hc.le
      exact Finset.inf'_le _ (Finset.mem_univ _)
  rw [hinf]
  field_simp

theorem noBetter_relabel (I : Instance N M) (hI : I.Valid) (σ : N' ≃ N) (τ : M' ≃ M) (c : ℝ)
    (hc : 0 < c) (ρ : ℝ) (h : NoAllocationBetterThan I ρ) :
    NoAllocationBetterThan (relabel I σ τ c) ρ := by
  intro A' β hβ hA'
  apply h (relAlloc σ τ A') β hβ
  intro b
  have := hA' (σ.symm b)
  rw [cost_relabel, wmms_relabel I hI σ τ c hc, Equiv.apply_symm_apply] at this
  exact this

theorem relabel_valid (I : Instance N M) (hI : I.Valid) (σ : N' ≃ N) (τ : M' ≃ M) (c : ℝ)
    (hc : 0 < c) : (relabel I σ τ c).Valid :=
  ⟨fun a => mul_pos hc (hI.1 _), fun a e => hI.2 _ _⟩

end Relabel

/-- Any instance can be relabelled onto `Fin n`, `Fin m` with weights normalized to sum `1`
and sorted decreasingly, preserving "no allocation better than `ρ`". -/
theorem exists_sorted_normalized {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N]
    [Fintype M] [DecidableEq M] (I : Instance N M) (hI : I.Valid) (ρ : ℝ)
    (h : NoAllocationBetterThan I ρ) :
    ∃ (n m : ℕ) (_ : NeZero n) (J : Instance (Fin n) (Fin m)),
      J.Valid ∧ J.Normalized ∧ Antitone J.w ∧ NoAllocationBetterThan J ρ := by
  set n := Fintype.card N
  set m := Fintype.card M
  have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : Fin n ≃ N := (Fintype.equivFin N).symm
  let τ : Fin m ≃ M := (Fintype.equivFin M).symm
  let g : Fin n → ℝ := fun i => - I.w (e i)
  let σ : Fin n ≃ N := (Tuple.sort g).trans e
  have hS : 0 < ∑ b, I.w b := Finset.sum_pos (fun b _ => hI.1 b) univ_nonempty
  set c := 1 / ∑ b, I.w b with hc_def
  have hc : 0 < c := by positivity
  refine ⟨n, m, hn, relabel I σ τ c, relabel_valid I hI σ τ c hc, ?_, ?_,
    noBetter_relabel I hI σ τ c hc ρ h⟩
  · show ∑ a, c * I.w (σ a) = 1
    rw [← Finset.mul_sum, Equiv.sum_comp σ (fun b => I.w b), hc_def]
    field_simp
  · intro i j hij
    have hm := Tuple.monotone_sort g hij
    show c * I.w (σ j) ≤ c * I.w (σ i)
    apply mul_le_mul_of_nonneg_left _ hc.le
    simp only [Function.comp, g] at hm
    show I.w (e (Tuple.sort g j)) ≤ I.w (e (Tuple.sort g i))
    linarith

end ChoresWMMS

open ChoresWMMS

theorem solution (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) :
    ∃ (n m : ℕ) (_ : NeZero n) (I : Instance (Fin n) (Fin m)),
      I.Valid ∧ I.Normalized ∧ Antitone I.w ∧ NoAllocationBetterThan I (2 - ϵ) := by
  set k := ⌊4 / ϵ ^ 2⌋₊ + 1 with hk_def
  have hk : 4 / ϵ ^ 2 < k := by
    rw [hk_def]; push_cast; exact Nat.lt_floor_add_one _
  have : NeZero k := ⟨by omega⟩
  have hW : ∀ a, WMMS (thm4Instance k) a = (thm4Instance k).w a :=
    fun a => lemma_2 ϵ hϵ0 hϵ1 k hk a
  have hV : (thm4Instance k).Valid :=
    ⟨fun a => T4.weight_pos _ _, fun a x => T4.cost_nonneg _ _ x⟩
  exact exists_sorted_normalized (thm4Instance k) hV (2 - ϵ) (t4_dual ϵ hϵ0 hϵ1 k hk hW)
