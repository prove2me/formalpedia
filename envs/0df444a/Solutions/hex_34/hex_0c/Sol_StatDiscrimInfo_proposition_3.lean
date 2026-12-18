-- Prove2me | solution 1 for StatDiscrimInfo.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:58:47.81868+00:00
-- url     : https://prove2.me/submissions/dec233b0-b775-4c5a-bd42-16f005863dcd

import Mathlib
import Definitions.hex_be.hex_03.Def_StatDiscrimInfo_WithinEps
import Definitions.hex_99.hex_65.Def_StatDiscrimInfo_NarrowsGap
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder
import Theorems.hex_76.hex_4a.Thm_StatDiscrimInfo_lemma_1
import Definitions.hex_af.hex_2d.Def_StatDiscrimInfo_Decomposition

namespace StatDiscrimInfo

/-- Symmetrization: the LR-type comparison of (unnormalized) expectations of a monotone function. -/
theorem aux_lr_expect {Θ : Type*} [Fintype Θ] [LinearOrder Θ] (r r' a : Θ → ℝ)
    (hlr : ∀ x y : Θ, x < y → r y * r' x ≤ r x * r' y) (ha : Monotone a) :
    (∑ x, r' x) * (∑ x, r x * a x) ≤ (∑ x, r x) * (∑ x, r' x * a x) := by
  have key : ∀ x y, 0 ≤ (r x * r' y - r y * r' x) * (a y - a x) := by
    intro x y
    rcases lt_trichotomy x y with h | h | h
    · exact mul_nonneg (by linarith [hlr x y h]) (by linarith [ha h.le])
    · subst h; simp
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hlr y x h]) (by linarith [ha h.le])
  have hsum : 0 ≤ ∑ x, ∑ y, (r x * r' y - r y * r' x) * (a y - a x) :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => key x y))
  have e1 : ∑ x, ∑ y, (r x * r' y - r y * r' x) * (a y - a x) =
      ∑ x, ∑ y, r x * r' y * (a y - a x) + ∑ x, ∑ y, r y * r' x * (a x - a y) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _; ring
  have e2 : ∑ x, ∑ y, r y * r' x * (a x - a y) = ∑ x, ∑ y, r x * r' y * (a y - a x) :=
    Finset.sum_comm
  have e3 : ∑ x, ∑ y, r x * r' y * (a y - a x) =
      (∑ x, r x) * (∑ x, r' x * a x) - (∑ x, r' x) * (∑ x, r x * a x) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun x y => r' x * (r y * a y)),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro y _; ring
  rw [e1, e2, e3] at hsum
  linarith

/-- Abel summation / first-order stochastic dominance on a finite linear order. -/
theorem aux_fosd_finset {S' : Type*} [LinearOrder S'] (D f : S' → ℝ) (hf : Monotone f)
    (T : Finset S') :
    (∀ y ∈ T, ∑ x ∈ T.filter (fun x => x ≤ y), D x ≤ 0) →
      ∀ c, (∀ x ∈ T, f x ≤ c) → c * ∑ x ∈ T, D x ≤ ∑ x ∈ T, D x * f x := by
  induction T using Finset.induction_on_max with
  | empty => intro _ c _; simp
  | insert a s ha ih =>
    intro hD c hc
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs : ∀ y ∈ s, ∑ x ∈ s.filter (fun x => x ≤ y), D x ≤ 0 := by
      intro y hy
      have := hD y (Finset.mem_insert_of_mem hy)
      rwa [Finset.filter_insert, if_neg (not_le.mpr (ha y hy))] at this
    have hall : ∑ x ∈ s, D x ≤ 0 := by
      rcases s.eq_empty_or_nonempty with h | h
      · simp [h]
      · have := hs (s.max' h) (s.max'_mem h)
        rwa [Finset.filter_true_of_mem (fun x hx => s.le_max' x hx)] at this
    have htot : ∑ x ∈ insert a s, D x ≤ 0 := by
      have := hD a (Finset.mem_insert_self a s)
      rwa [Finset.filter_true_of_mem] at this
      intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact h.le
      · exact (ha x h).le
    have ih' := ih hs (f a) (fun x hx => hf (ha x hx).le)
    have hfa : f a ≤ c := hc a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert has, Finset.sum_insert has]
    rw [Finset.sum_insert has] at htot
    nlinarith

theorem aux_fosd {S' : Type*} [Fintype S'] [LinearOrder S'] (D f : S' → ℝ) (hf : Monotone f)
    (hD : ∀ y, ∑ x ∈ Finset.univ.filter (fun x => x ≤ y), D x ≤ 0) (h0 : ∑ x, D x = 0) :
    0 ≤ ∑ x, D x * f x := by
  have hb : ∃ c, ∀ x ∈ (Finset.univ : Finset S'), f x ≤ c := by
    rcases (Finset.univ : Finset S').eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨Finset.univ.sup' h f, fun x _ => Finset.le_sup' f (Finset.mem_univ x)⟩
  obtain ⟨c, hc⟩ := hb
  have := aux_fosd_finset D f hf Finset.univ (fun y _ => hD y) c hc
  rw [h0, mul_zero] at this
  exact this

variable {Θ : Type*} [Fintype Θ] {S S' : Type*} [Fintype S] [Fintype S']

theorem aux_den_pos (q : FullSupportDist Θ) (σ : SignalStructure Θ S) (s : S) :
    0 < ∑ θ, q.prob θ * σ.π s θ := by
  obtain ⟨θ0, h0⟩ := σ.pos s
  exact lt_of_lt_of_le (mul_pos (q.pos θ0) h0)
    (Finset.single_le_sum (f := fun θ => q.prob θ * σ.π s θ)
      (fun θ _ => mul_nonneg (q.pos θ).le (σ.nonneg s θ)) (Finset.mem_univ θ0))

theorem aux_post_expect (q : FullSupportDist Θ) (σ : SignalStructure Θ S) (s : S) (a : Θ → ℝ) :
    ∑ θ, posterior q σ s θ * a θ = (∑ θ, q.prob θ * σ.π s θ * a θ) / ∑ θ, q.prob θ * σ.π s θ := by
  unfold posterior
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro θ _; ring

theorem aux_post_sum (q : FullSupportDist Θ) (σ : SignalStructure Θ S) (s : S) :
    ∑ θ, posterior q σ s θ = 1 := by
  have := aux_post_expect q σ s (fun _ => 1)
  simp only [mul_one] at this
  rw [this, div_self (aux_den_pos q σ s).ne']

theorem aux_indPay_le (A : Firm Θ) (q : FullSupportDist Θ) (σ : SignalStructure Θ S) (s : S)
    (a : Θ → ℝ) (ha : a ∈ A.tasks) : ∑ θ, posterior q σ s θ * a θ ≤ indPay A q σ s :=
  Finset.le_sup' (fun a => ∑ θ, posterior q σ s θ * a θ) ha

theorem aux_indPay_sel (A : Firm Θ) (q : FullSupportDist Θ) (σ : SignalStructure Θ S)
    (â : S → Θ → ℝ) (hâ : IsSelection A q σ â) (s : S) :
    indPay A q σ s = ∑ θ, posterior q σ s θ * â s θ :=
  le_antisymm (Finset.sup'_le _ _ (fun a ha => (hâ s).2 a ha)) (aux_indPay_le A q σ s _ (hâ s).1)

theorem aux_exists_sel (A : Firm Θ) (q : FullSupportDist Θ) (σ : SignalStructure Θ S) :
    ∃ â, IsSelection A q σ â := by
  have : ∀ s, ∃ a ∈ A.tasks, ∀ b ∈ A.tasks,
      ∑ θ, posterior q σ s θ * b θ ≤ ∑ θ, posterior q σ s θ * a θ :=
    fun s => Finset.exists_max_image A.tasks _ A.nonempty
  choose â h1 h2 using this
  exact ⟨â, fun s => ⟨h1 s, h2 s⟩⟩

/-- average pay as a sum over signals -/
theorem aux_avgPay_signal (A : Firm Θ) (p q : FullSupportDist Θ) (σ : SignalStructure Θ S) :
    avgPay A p q σ = ∑ s, (∑ θ, p.prob θ * σ.π s θ) * indPay A q σ s := by
  unfold avgPay
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro θ _; ring

end StatDiscrimInfo

universe u v w

namespace StatDiscrimInfo

theorem aux_prob_le_one {Θ : Type*} [Fintype Θ] (q : FullSupportDist Θ) (θ : Θ) : q.prob θ ≤ 1 := by
  rw [← q.sum_one]
  exact Finset.single_le_sum (f := q.prob) (fun θ _ => (q.pos θ).le) (Finset.mem_univ θ)

theorem aux_post_nonneg {Θ : Type*} [Fintype Θ] {S : Type*} [Fintype S] (q : FullSupportDist Θ)
    (σ : SignalStructure Θ S) (s : S) (θ : Θ) : 0 ≤ posterior q σ s θ :=
  div_nonneg (mul_nonneg (q.pos θ).le (σ.nonneg s θ)) (aux_den_pos q σ s).le

theorem aux_post_small {Θ : Type*} [Fintype Θ] {S : Type*} [Fintype S] (q : FullSupportDist Θ)
    (σ : SignalStructure Θ S) (s : S) (θs : Θ) (ε m : ℝ) (hε : 0 ≤ ε) (hm : 0 < m)
    (hmq : m ≤ q.prob θs) (hw : ∀ θ, θ ≠ θs → σ.π s θ ≤ ε * σ.π s θs) (θ : Θ) (hθ : θ ≠ θs) :
    posterior q σ s θ ≤ ε / m := by
  have hD := aux_den_pos q σ s
  unfold posterior
  rw [div_le_iff₀ hD]
  have h1 : q.prob θ * σ.π s θ ≤ ε * σ.π s θs := by
    calc q.prob θ * σ.π s θ ≤ 1 * σ.π s θ :=
          mul_le_mul_of_nonneg_right (aux_prob_le_one q θ) (σ.nonneg s θ)
      _ ≤ ε * σ.π s θs := by rw [one_mul]; exact hw θ hθ
  have h2 : ε * σ.π s θs ≤ ε / m * (q.prob θs * σ.π s θs) := by
    have : ε * σ.π s θs = ε / m * (m * σ.π s θs) := by field_simp
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hε hm.le)
    exact mul_le_mul_of_nonneg_right hmq (σ.nonneg s θs)
  have h3 : q.prob θs * σ.π s θs ≤ ∑ θ', q.prob θ' * σ.π s θ' :=
    Finset.single_le_sum (f := fun θ' => q.prob θ' * σ.π s θ')
      (fun θ' _ => mul_nonneg (q.pos θ').le (σ.nonneg s θ')) (Finset.mem_univ θs)
  have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg hε hm.le)
  linarith

theorem aux_expect_diff {Θ : Type*} [Fintype Θ] {S : Type*} [Fintype S]
    (qI qJ : FullSupportDist Θ) (σ : SignalStructure Θ S) (s : S) (θs : Θ) (ε m M : ℝ)
    (hε : 0 ≤ ε) (hm : 0 < m) (hmI : m ≤ qI.prob θs) (hmJ : m ≤ qJ.prob θs)
    (hw : ∀ θ, θ ≠ θs → σ.π s θ ≤ ε * σ.π s θs) (a : Θ → ℝ) (ha : ∀ θ, |a θ| ≤ M) :
    ∑ θ, posterior qI σ s θ * a θ - ∑ θ, posterior qJ σ s θ * a θ ≤
      (Fintype.card Θ : ℝ) * (ε / m * (2 * M)) := by
  have e : ∑ θ, posterior qI σ s θ * a θ - ∑ θ, posterior qJ σ s θ * a θ =
      ∑ θ, (posterior qI σ s θ - posterior qJ σ s θ) * (a θ - a θs) := by
    have hI := aux_post_sum qI σ s
    have hJ := aux_post_sum qJ σ s
    have : ∑ θ, (posterior qI σ s θ - posterior qJ σ s θ) * (a θ - a θs) =
        (∑ θ, posterior qI σ s θ * a θ - ∑ θ, posterior qJ σ s θ * a θ) -
          a θs * (∑ θ, posterior qI σ s θ - ∑ θ, posterior qJ σ s θ) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro θ _; ring
    rw [this, hI, hJ]; ring
  rw [e]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (ha θs)
  have hb : ∀ θ, (posterior qI σ s θ - posterior qJ σ s θ) * (a θ - a θs) ≤ ε / m * (2 * M) := by
    intro θ
    by_cases hθ : θ = θs
    · subst hθ; simp only [sub_self, mul_zero]
      exact mul_nonneg (div_nonneg hε hm.le) (by linarith)
    · have p1 := aux_post_small qI σ s θs ε m hε hm hmI hw θ hθ
      have p2 := aux_post_small qJ σ s θs ε m hε hm hmJ hw θ hθ
      have n1 := aux_post_nonneg qI σ s θ
      have n2 := aux_post_nonneg qJ σ s θ
      have d1 : |posterior qI σ s θ - posterior qJ σ s θ| ≤ ε / m := by
        rw [abs_sub_le_iff]; constructor <;> linarith
      have d2 : |a θ - a θs| ≤ 2 * M := by
        have := abs_sub (a θ) (a θs); linarith [ha θ, ha θs]
      calc (posterior qI σ s θ - posterior qJ σ s θ) * (a θ - a θs)
          ≤ |(posterior qI σ s θ - posterior qJ σ s θ) * (a θ - a θs)| := le_abs_self _
        _ = |posterior qI σ s θ - posterior qJ σ s θ| * |a θ - a θs| := abs_mul _ _
        _ ≤ ε / m * (2 * M) := mul_le_mul d1 d2 (abs_nonneg _) (div_nonneg hε hm.le)
  calc ∑ θ, (posterior qI σ s θ - posterior qJ σ s θ) * (a θ - a θs)
      ≤ ∑ _θ : Θ, ε / m * (2 * M) := Finset.sum_le_sum (fun θ _ => hb θ)
    _ = (Fintype.card Θ : ℝ) * (ε / m * (2 * M)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end StatDiscrimInfo

open StatDiscrimInfo in
theorem solution {Θ : Type u} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    {S : Type v} [Fintype S]
    (A : Firm Θ) (p qI qJ : FullSupportDist Θ) (σ : SignalStructure Θ S)
    (hIJ : LRge qI qJ)
    (hA : A.IsMonotone ∨ 0 ≤ avgPay A p qI σ - avgPay A p qJ σ) :
    ∃ ε : ℝ, 0 ≤ ε ∧
      (∀ (S' : Type w) [Fintype S'] (σ' : SignalStructure Θ S'),
        WithinEps ε σ' → NarrowsGap A p qI qJ σ σ') ∧
      (avgPay A p qI σ - avgPay A p qJ σ ≠ 0 → 0 < ε) := by
  set η := avgPay A p qI σ - avgPay A p qJ σ with hηdef
  have hη : 0 ≤ η := by
    rcases hA with hA | hA
    · have := (lemma_1 p qJ qI).1 hIJ S σ A hA
      linarith
    · exact hA
  set m := Finset.univ.inf' Finset.univ_nonempty (fun θ => min (qI.prob θ) (qJ.prob θ)) with hmdef
  have hm : 0 < m := by
    rw [hmdef, Finset.lt_inf'_iff]
    intro θ _; exact lt_min (qI.pos θ) (qJ.pos θ)
  have hmI : ∀ θ, m ≤ qI.prob θ := fun θ =>
    le_trans (Finset.inf'_le _ (Finset.mem_univ θ)) (min_le_left _ _)
  have hmJ : ∀ θ, m ≤ qJ.prob θ := fun θ =>
    le_trans (Finset.inf'_le _ (Finset.mem_univ θ)) (min_le_right _ _)
  set M := ∑ a ∈ A.tasks, ∑ θ, |a θ| with hMdef
  have hM : ∀ a ∈ A.tasks, ∀ θ, |a θ| ≤ M := by
    intro a ha θ
    calc |a θ| ≤ ∑ θ, |a θ| := Finset.single_le_sum (f := fun θ => |a θ|)
            (fun θ _ => abs_nonneg _) (Finset.mem_univ θ)
      _ ≤ M := Finset.single_le_sum (f := fun a => ∑ θ, |a θ|)
            (fun a _ => Finset.sum_nonneg (fun θ _ => abs_nonneg _)) ha
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun θ _ => abs_nonneg _))
  set n := (Fintype.card Θ : ℝ) with hndef
  have hn : 0 < n := by rw [hndef]; exact_mod_cast Fintype.card_pos
  refine ⟨η * m / (2 * (M + 1) * n), by positivity, ?_, ?_⟩
  · intro S' _ σ' hW
    set ε := η * m / (2 * (M + 1) * n) with hεdef
    have hε : 0 ≤ ε := by positivity
    have hbound : n * (ε / m * (2 * M)) ≤ η := by
      rw [hεdef]
      have : n * (η * m / (2 * (M + 1) * n) / m * (2 * M)) = η * (M / (M + 1)) := by
        field_simp
      rw [this]
      have : M / (M + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    have hsig : ∀ s', indPay A qI σ' s' ≤ indPay A qJ σ' s' + η := by
      intro s'
      obtain ⟨θs, hw⟩ := hW s'
      apply Finset.sup'_le
      intro a ha
      have h1 := aux_expect_diff qI qJ σ' s' θs ε m M hε hm (hmI θs) (hmJ θs) hw a (hM a ha)
      have h2 := aux_indPay_le A qJ σ' s' a ha
      rw [← hndef] at h1
      linarith
    unfold NarrowsGap
    rw [← hηdef]
    have : avgPay A p qI σ' - avgPay A p qJ σ' =
        ∑ θ, p.prob θ * ∑ s', σ'.π s' θ * (indPay A qI σ' s' - indPay A qJ σ' s') := by
      unfold avgPay
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro θ _
      rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      apply Finset.sum_congr rfl; intro s' _; ring
    rw [this]
    calc ∑ θ, p.prob θ * ∑ s', σ'.π s' θ * (indPay A qI σ' s' - indPay A qJ σ' s')
        ≤ ∑ θ, p.prob θ * ∑ s', σ'.π s' θ * η := by
          apply Finset.sum_le_sum; intro θ _
          apply mul_le_mul_of_nonneg_left _ (p.pos θ).le
          apply Finset.sum_le_sum; intro s' _
          apply mul_le_mul_of_nonneg_left _ (σ'.nonneg s' θ)
          linarith [hsig s']
      _ = η := by
          simp_rw [← Finset.sum_mul, σ'.sum_one, one_mul, ← Finset.sum_mul, p.sum_one, one_mul]
  · intro hne
    have : 0 < η := lt_of_le_of_ne hη (Ne.symm hne)
    positivity


