-- Prove2me | Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
-- name    : CommThresholdPR_StrongConverse_LibDiv
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:31:25.796132+00:00
-- url     : https://prove2.me/theorems/379c3988-7d40-41a1-9a82-3d300eef8db9
-- title:
--   TV, relative entropy, Pinsker and binary entropy library (Exact Communication Threshold)
-- statement:
--   A support library on distances between finite probability laws, built on `Def_CommThresholdPR_StrongConverse_LibCore`.
--
--   It proves for finite laws: basic properties of total variation $\mathrm{TV}(p,q)=\tfrac12\sum_z|p(z)-q(z)|$ (symmetry, triangle inequality, data processing, $|p(E)-q(E)|\le\mathrm{TV}$, convexity over mixtures, maximal-coupling decomposition); properties of the relative entropy $D(q\|p)$ in bits with value $+\infty$ at a support mismatch (nonnegativity, data processing, $D(p(\cdot\mid E)\|p)=\log_2(1/p(E))$, convexity in the first argument); Pinsker's inequality
--   $$
--   \mathrm{TV}(q,p)\le\sqrt{\tfrac{\ln 2}{2}\,D(q\|p)};
--   $$
--   and facts about the binary entropy $h$ (nonnegativity, $h\le 1$, monotonicity on $[0,1/2]$, and $h(t)\le 3\sqrt t$, Fact 2.6 of the paper).
--
--   Source: Suruga, *The Exact Communication Threshold for Parallel Repetition*, §2.3–2.4 (Facts 2.1, 2.3) and Appendix A.1.
-- source:
--   Suruga, STOC 2027 submission #304, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/304.pdf, §2.3–2.4 (Facts 2.1, 2.3), Appendix A.1 (Fact 2.6)

import Definitions.hex_e9.hex_c9.Def_CommThresholdPR_StrongConverse_LibCore

/-!
# CT.Div — total variation, relative entropy, Pinsker, binary entropy

Interface module (owner: fork DIV).
-/

noncomputable section
open scoped BigOperators

namespace CommThresholdPR.StrongConverse

section TV
variable {Ω : Type} [Fintype Ω]

omit [Fintype Ω] in
theorem div_pmf_ext (p q : PMF Ω) (h : ∀ ω, (p ω).toReal = (q ω).toReal) : p = q := by
  ext ω
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top ω) (q.apply_ne_top ω)).1 (h ω)

theorem div_tv_def (p q : PMF Ω) : tv p q = (∑ z, |(p z).toReal - (q z).toReal|) / 2 := rfl

theorem tv_nonneg (p q : PMF Ω) : 0 ≤ tv p q := by
  rw [div_tv_def]; exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem tv_comm (p q : PMF Ω) : tv p q = tv q p := by
  simp only [div_tv_def, abs_sub_comm]

theorem tv_self (p : PMF Ω) : tv p p = 0 := by
  simp [div_tv_def]

theorem tv_le_one (p q : PMF Ω) : tv p q ≤ 1 := by
  rw [div_tv_def]
  have h : ∑ z, |(p z).toReal - (q z).toReal| ≤ ∑ z, ((p z).toReal + (q z).toReal) :=
    Finset.sum_le_sum fun z _ => by
      have := pmf_toReal_nonneg p z; have := pmf_toReal_nonneg q z
      rw [abs_le]; constructor <;> linarith
  rw [Finset.sum_add_distrib, pmf_sum_toReal, pmf_sum_toReal] at h
  linarith

theorem tv_triangle (p q r : PMF Ω) : tv p r ≤ tv p q + tv q r := by
  simp only [div_tv_def]
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun z _ => abs_sub_le _ _ _

theorem tv_map_le {Z : Type} [Fintype Z] (p q : PMF Ω) (f : Ω → Z) :
    tv (p.map f) (q.map f) ≤ tv p q := by
  classical
  simp only [div_tv_def]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [map_apply_toReal]
  calc ∑ z, |(∑ a, if f a = z then (p a).toReal else 0) - ∑ a, if f a = z then (q a).toReal else 0|
      ≤ ∑ z, ∑ a, if f a = z then |(p a).toReal - (q a).toReal| else 0 := by
        apply Finset.sum_le_sum; intro z _
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro a _; split_ifs <;> simp
    _ = ∑ a, |(p a).toReal - (q a).toReal| := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_ite_eq]; simp

/-- Expectations of `[0,1]`-valued functions differ by at most the TV distance. -/
theorem abs_expect_sub_le_tv (p q : PMF Ω) (f : Ω → ℝ) (h0 : ∀ ω, 0 ≤ f ω)
    (h1 : ∀ ω, f ω ≤ 1) :
    |∑ ω, (p ω).toReal * f ω - ∑ ω, (q ω).toReal * f ω| ≤ tv p q := by
  rw [div_tv_def]
  have hs : ∑ ω, ((p ω).toReal - (q ω).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, pmf_sum_toReal, pmf_sum_toReal]; ring
  have : ∑ ω, (p ω).toReal * f ω - ∑ ω, (q ω).toReal * f ω =
      ∑ ω, ((p ω).toReal - (q ω).toReal) * (f ω - 1 / 2) := by
    have e : ∑ ω, ((p ω).toReal - (q ω).toReal) * (f ω - 1 / 2) =
        ∑ ω, ((p ω).toReal - (q ω).toReal) * f ω -
          (1 / 2) * ∑ ω, ((p ω).toReal - (q ω).toReal) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ω _; ring
    rw [e, hs, ← Finset.sum_sub_distrib]; simp only [sub_mul]; ring
  rw [this]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_div]
  apply Finset.sum_le_sum; intro ω _
  rw [abs_mul]
  have : |f ω - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [h0 ω, h1 ω]
  have := abs_nonneg ((p ω).toReal - (q ω).toReal)
  nlinarith

theorem abs_prob_sub_le_tv (p q : PMF Ω) (E : Ω → Prop) :
    |prob p E - prob q E| ≤ tv p q := by
  classical
  have h := abs_expect_sub_le_tv p q (fun ω => if E ω then 1 else 0)
    (fun ω => by split_ifs <;> norm_num) (fun ω => by split_ifs <;> norm_num)
  rw [prob_def p E, prob_def q E]
  convert h using 3 <;> apply Finset.sum_congr rfl <;> intro ω _ <;> split_ifs <;> simp

/-- TV distance is jointly convex over a common finite mixture. -/
theorem tv_bind_le {I : Type} [Fintype I] (w : PMF I) (p q : I → PMF Ω) :
    tv (w.bind p) (w.bind q) ≤ ∑ i, (w i).toReal * tv (p i) (q i) := by
  simp only [div_tv_def, bind_apply_toReal]
  calc (∑ z, |∑ a, (w a).toReal * (p a z).toReal - ∑ a, (w a).toReal * (q a z).toReal|) / 2
      ≤ (∑ z, ∑ a, (w a).toReal * |(p a z).toReal - (q a z).toReal|) / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply Finset.sum_le_sum; intro z _
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro a _
        rw [← mul_sub, abs_mul, abs_of_nonneg (pmf_toReal_nonneg _ _)]
    _ = ∑ i, (w i).toReal * ((∑ z, |(p i z).toReal - (q i z).toReal|) / 2) := by
        rw [Finset.sum_comm, Finset.sum_div]; apply Finset.sum_congr rfl; intro i _
        rw [← Finset.mul_sum]; ring

theorem tv_decomposition (p q : PMF Ω) (ht : 0 < tv p q) (ht1 : tv p q < 1) :
    ∃ ρ p' q' : PMF Ω,
      (∀ ω, (p ω).toReal = (1 - tv p q) * (ρ ω).toReal + tv p q * (p' ω).toReal) ∧
      (∀ ω, (q ω).toReal = (1 - tv p q) * (ρ ω).toReal + tv p q * (q' ω).toReal) := by
  set t := tv p q with ht_def
  have hsum : ∑ ω, |(p ω).toReal - (q ω).toReal| = 2 * t := by rw [ht_def, div_tv_def]; ring
  have hP := pmf_sum_toReal p
  have hQ := pmf_sum_toReal q
  -- weights
  let m : Ω → ℝ := fun ω => min (p ω).toReal (q ω).toReal / (1 - t)
  let a : Ω → ℝ := fun ω => max ((p ω).toReal - (q ω).toReal) 0 / t
  let b : Ω → ℝ := fun ω => max ((q ω).toReal - (p ω).toReal) 0 / t
  have h1t : 0 < 1 - t := by linarith
  have hm0 : ∀ ω, 0 ≤ m ω := fun ω => div_nonneg (le_min (pmf_toReal_nonneg _ _)
    (pmf_toReal_nonneg _ _)) h1t.le
  have ha0 : ∀ ω, 0 ≤ a ω := fun ω => div_nonneg (le_max_right _ _) ht.le
  have hb0 : ∀ ω, 0 ≤ b ω := fun ω => div_nonneg (le_max_right _ _) ht.le
  have minf : ∀ x y : ℝ, min x y = (x + y - |x - y|) / 2 := by
    intro x y; rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have maxf : ∀ x y : ℝ, max (x - y) 0 = (x - y + |x - y|) / 2 := by
    intro x y; rcases le_total x y with h | h
    · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
  have hms : ∑ ω, m ω = 1 := by
    simp only [m, ← Finset.sum_div, minf, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hP, hQ, hsum]
    field_simp; ring
  have has : ∑ ω, a ω = 1 := by
    simp only [a, ← Finset.sum_div, maxf, Finset.sum_add_distrib, Finset.sum_sub_distrib, hP, hQ,
      hsum]
    field_simp; ring
  have hbs : ∑ ω, b ω = 1 := by
    have hsum' : ∑ ω, |(q ω).toReal - (p ω).toReal| = 2 * t := by
      rw [← hsum]; exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
    simp only [b, ← Finset.sum_div, maxf, Finset.sum_add_distrib, Finset.sum_sub_distrib, hP, hQ,
      hsum']
    field_simp; ring
  have mk : ∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → ∑ ω, f ω = 1 →
      ∃ r : PMF Ω, ∀ ω, (r ω).toReal = f ω := by
    intro f hf hs
    refine ⟨PMF.ofFintype (fun ω => ENNReal.ofReal (f ω)) ?_, fun ω => ?_⟩
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hf ω), hs, ENNReal.ofReal_one]
    · simp [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hf ω)]
  obtain ⟨ρ, hρ⟩ := mk m hm0 hms
  obtain ⟨p', hp'⟩ := mk a ha0 has
  obtain ⟨q', hq'⟩ := mk b hb0 hbs
  refine ⟨ρ, p', q', fun ω => ?_, fun ω => ?_⟩
  · rw [hρ, hp']; simp only [m, a]
    field_simp
    rcases le_total (p ω).toReal (q ω).toReal with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  · rw [hρ, hq']; simp only [m, b]
    field_simp
    rcases le_total (p ω).toReal (q ω).toReal with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

end TV

section Divergence
variable {Ω : Type} [Fintype Ω]

def divSum (q p : PMF Ω) : ℝ :=
  ∑ z, (q z).toReal * Real.logb 2 ((q z).toReal / (p z).toReal)

theorem div_divSum_eq (q p : PMF Ω) :
    divSum q p = (∑ z, (q z).toReal * Real.log ((q z).toReal / (p z).toReal)) / Real.log 2 := by
  unfold divSum; rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro z _; rw [Real.logb]; ring

theorem divergence_eq_divSum (q p : PMF Ω) (h : ∀ z, p z = 0 → q z = 0) :
    divergence q p = ((divSum q p : ℝ) : EReal) := by
  unfold divergence divSum
  rw [if_neg]
  rintro ⟨z, hq, hp⟩; exact hq (h z hp)

theorem divergence_eq_top (q p : PMF Ω) (h : ∃ z, q z ≠ 0 ∧ p z = 0) :
    divergence q p = ⊤ := by
  unfold divergence; rw [if_pos h]

omit [Fintype Ω] in
theorem div_toReal_ac {q p : PMF Ω} (h : ∀ z, p z = 0 → q z = 0) (z : Ω) :
    (p z).toReal = 0 → (q z).toReal = 0 := by
  intro hz
  rw [ENNReal.toReal_eq_zero_iff] at hz ⊢
  rcases hz with hz | hz
  · exact Or.inl (h z hz)
  · exact absurd hz (p.apply_ne_top z)

theorem div_term_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp; linarith
  have hb' : 0 < b := by
    rcases hb.eq_or_lt with h | h
    · exact absurd (hab h.symm) ha'.ne'
    · exact h
  have h1 := Real.log_le_sub_one_of_pos (div_pos hb' ha')
  have h2 : Real.log (a / b) = - Real.log (b / a) := by
    rw [← Real.log_inv, inv_div]
  rw [h2]
  have : a * (b / a - 1) = b - a := by field_simp
  nlinarith

theorem divSum_nonneg (q p : PMF Ω) (h : ∀ z, p z = 0 → q z = 0) : 0 ≤ divSum q p := by
  rw [div_divSum_eq]
  apply div_nonneg _ (Real.log_pos (by norm_num)).le
  have : ∑ z, ((q z).toReal - (p z).toReal) ≤
      ∑ z, (q z).toReal * Real.log ((q z).toReal / (p z).toReal) :=
    Finset.sum_le_sum fun z _ => div_term_ge _ _ (pmf_toReal_nonneg _ _)
      (pmf_toReal_nonneg _ _) (div_toReal_ac h z)
  rw [Finset.sum_sub_distrib, pmf_sum_toReal, pmf_sum_toReal, sub_self] at this
  exact this

theorem divergence_nonneg (q p : PMF Ω) : 0 ≤ divergence q p := by
  by_cases h : ∃ z, q z ≠ 0 ∧ p z = 0
  · rw [divergence_eq_top q p h]; exact le_top
  · push Not at h
    have h' : ∀ z, p z = 0 → q z = 0 := fun z hz => by
      by_contra hq; exact h z hq |> fun hh => hh hz
    rw [divergence_eq_divSum q p h']
    exact EReal.coe_nonneg.2 (divSum_nonneg q p h')

theorem divergence_self (p : PMF Ω) : divergence p p = 0 := by
  rw [divergence_eq_divSum p p (fun _ h => h)]
  unfold divSum
  have : ∀ z, (p z).toReal * Real.logb 2 ((p z).toReal / (p z).toReal) = 0 := by
    intro z
    rcases (pmf_toReal_nonneg p z).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [div_self h.ne']; simp
  simp [this]

/-- Log-sum inequality. -/
theorem div_logsum {α : Type} (s : Finset α) (u v : α → ℝ) (hu : ∀ a, 0 ≤ u a)
    (hv : ∀ a, 0 ≤ v a) (hac : ∀ a, v a = 0 → u a = 0) :
    (∑ a ∈ s, u a) * Real.log ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) ≤
      ∑ a ∈ s, u a * Real.log (u a / v a) := by
  set V := ∑ a ∈ s, v a with hV
  set U := ∑ a ∈ s, u a with hU
  rcases (Finset.sum_nonneg fun a (_ : a ∈ s) => hv a).eq_or_lt with h0 | hpos
  · have hz : ∀ a ∈ s, v a = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hv a).1 h0.symm
    have hU0 : U = 0 := Finset.sum_eq_zero fun a ha => hac a (hz a ha)
    rw [hU0, zero_mul]
    apply Finset.sum_nonneg; intro a ha; rw [hac a (hz a ha)]; simp
  · have hJ := (Real.convexOn_mul_log).map_sum_le (t := s) (w := fun a => v a / V)
      (p := fun a => u a / v a) (fun a _ => div_nonneg (hv a) hpos.le)
      (by rw [← Finset.sum_div, div_self hpos.ne']) (fun a _ => div_nonneg (hu a) (hv a))
    simp only [smul_eq_mul] at hJ
    have e1 : ∑ a ∈ s, v a / V * (u a / v a) = U / V := by
      rw [hU, Finset.sum_div]; apply Finset.sum_congr rfl; intro a _
      rcases (hv a).eq_or_lt with h | h
      · rw [← h, hac a h.symm]; simp
      · field_simp
    have e2 : ∑ a ∈ s, v a / V * (u a / v a * Real.log (u a / v a)) =
        (∑ a ∈ s, u a * Real.log (u a / v a)) / V := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _
      rcases (hv a).eq_or_lt with h | h
      · rw [← h, hac a h.symm]; simp
      · field_simp
    rw [e1, e2] at hJ
    have := mul_le_mul_of_nonneg_left hJ hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at this
    have hV0 : V ≠ 0 := by rw [hV]; exact hpos.ne'
    calc U * Real.log (U / V) = V * (U / V * Real.log (U / V)) := by field_simp
      _ ≤ _ := this

theorem divergence_map_le {Z : Type} [Fintype Z] (q p : PMF Ω) (f : Ω → Z) :
    divergence (q.map f) (p.map f) ≤ divergence q p := by
  classical
  by_cases h : ∃ z, q z ≠ 0 ∧ p z = 0
  · rw [divergence_eq_top q p h]; exact le_top
  push Not at h
  have hac : ∀ z, p z = 0 → q z = 0 := fun z hz => by
    by_contra hq; exact h z hq hz
  have hacR := div_toReal_ac hac
  have hacm : ∀ z, (p.map f) z = 0 → (q.map f) z = 0 := by
    intro z hz
    have hz' : ((p.map f) z).toReal = 0 := by rw [hz]; rfl
    rw [map_apply_toReal] at hz'
    have hall : ∀ a ∈ Finset.univ, (if f a = z then (p a).toReal else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => by
        split_ifs <;> simp).1 hz'
    have : ((q.map f) z).toReal = 0 := by
      rw [map_apply_toReal]; apply Finset.sum_eq_zero; intro a _
      have := hall a (Finset.mem_univ a)
      split_ifs at this ⊢ with hfa
      · exact hacR a this
      · rfl
    rw [ENNReal.toReal_eq_zero_iff] at this
    exact this.resolve_right ((q.map f).apply_ne_top z)
  rw [divergence_eq_divSum q p hac, divergence_eq_divSum _ _ hacm, EReal.coe_le_coe_iff,
    div_divSum_eq, div_divSum_eq]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  simp only [map_apply_toReal]
  calc ∑ z, (∑ a, if f a = z then (q a).toReal else 0) *
        Real.log ((∑ a, if f a = z then (q a).toReal else 0) /
          ∑ a, if f a = z then (p a).toReal else 0)
      ≤ ∑ z, ∑ a, if f a = z then
          (q a).toReal * Real.log ((q a).toReal / (p a).toReal) else 0 := by
        apply Finset.sum_le_sum; intro z _
        have := div_logsum (Finset.univ.filter fun a => f a = z) (fun a => (q a).toReal)
          (fun a => (p a).toReal) (pmf_toReal_nonneg q) (pmf_toReal_nonneg p) hacR
        simpa only [Finset.sum_filter] using this
    _ = ∑ a, (q a).toReal * Real.log ((q a).toReal / (p a).toReal) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_ite_eq]; simp

theorem divergence_condition (p : PMF Ω) (E : Ω → Prop) (h : 0 < prob p E) :
    divergence (condition p E) p = ((Real.logb 2 (1 / prob p E) : ℝ) : EReal) := by
  classical
  have hac : ∀ z, p z = 0 → condition p E z = 0 := by
    intro z hz
    by_contra hc
    have : z ∈ (condition p E).support := hc
    rw [mem_support_condition p E h] at this
    exact this.1 hz
  rw [divergence_eq_divSum _ _ hac, EReal.coe_eq_coe_iff]
  unfold divSum
  simp only [condition_apply_toReal p E h]
  have : ∀ z, (if E z then (p z).toReal / prob p E else 0) *
      Real.logb 2 ((if E z then (p z).toReal / prob p E else 0) / (p z).toReal) =
      (if E z then (p z).toReal else 0) / prob p E * Real.logb 2 (1 / prob p E) := by
    intro z
    split_ifs with hE
    · rcases (pmf_toReal_nonneg p z).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · congr 2; field_simp
    · simp
  simp only [this, ← Finset.sum_mul, ← Finset.sum_div, ← prob_def, div_self h.ne', one_mul]

theorem divergence_bind_le {I : Type} [Fintype I] (w : PMF I) (q : I → PMF Ω) (p : PMF Ω)
    (d : I → ℝ) (hd : ∀ i, w i ≠ 0 → divergence (q i) p ≤ ((d i : ℝ) : EReal)) :
    divergence (w.bind q) p ≤ ((∑ i, (w i).toReal * d i : ℝ) : EReal) := by
  classical
  have hac : ∀ i, w i ≠ 0 → ∀ z, p z = 0 → q i z = 0 := by
    intro i hi z hz
    by_contra hq
    have := hd i hi
    rw [divergence_eq_top _ _ ⟨z, hq, hz⟩] at this
    exact absurd this (not_le.2 (EReal.coe_lt_top _))
  have hbs : ∀ i, w i ≠ 0 → divSum (q i) p ≤ d i := by
    intro i hi
    have := hd i hi
    rw [divergence_eq_divSum _ _ (hac i hi), EReal.coe_le_coe_iff] at this
    exact this
  have hacb : ∀ z, p z = 0 → (w.bind q) z = 0 := by
    intro z hz
    have : ((w.bind q) z).toReal = 0 := by
      rw [bind_apply_toReal]; apply Finset.sum_eq_zero; intro i _
      by_cases hi : w i = 0
      · simp [hi]
      · rw [hac i hi z hz]; simp
    rw [ENNReal.toReal_eq_zero_iff] at this
    exact this.resolve_right ((w.bind q).apply_ne_top z)
  rw [divergence_eq_divSum _ _ hacb, EReal.coe_le_coe_iff]
  calc divSum (w.bind q) p ≤ ∑ i, (w i).toReal * divSum (q i) p := by
        rw [div_divSum_eq]
        simp only [div_divSum_eq, mul_div_assoc', ← Finset.sum_div]
        apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
        simp only [bind_apply_toReal, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum; intro z _
        set c := (p z).toReal with hcdef
        rcases (pmf_toReal_nonneg p z).eq_or_lt with hc | hc
        · rw [← hcdef] at hc; rw [← hc]; simp
        · have key : ∀ x : ℝ, 0 ≤ x → x * Real.log (x / c) = x * Real.log x - x * Real.log c := by
            intro x hx
            rcases hx.eq_or_lt with h0 | h0
            · rw [← h0]; simp
            · rw [Real.log_div h0.ne' hc.ne']; ring
          have hm : 0 ≤ ∑ i, (w i).toReal * (q i z).toReal :=
            Finset.sum_nonneg fun i _ => mul_nonneg (pmf_toReal_nonneg _ _) (pmf_toReal_nonneg _ _)
          rw [key _ hm]
          have hJ := (Real.convexOn_mul_log).map_sum_le (t := Finset.univ)
            (w := fun i => (w i).toReal) (p := fun i => (q i z).toReal)
            (fun i _ => pmf_toReal_nonneg _ _) (pmf_sum_toReal w) (fun i _ => pmf_toReal_nonneg _ _)
          simp only [smul_eq_mul] at hJ
          have : ∀ i, (w i).toReal * ((q i z).toReal * Real.log ((q i z).toReal / c)) =
              (w i).toReal * ((q i z).toReal * Real.log (q i z).toReal) -
                (w i).toReal * (q i z).toReal * Real.log c := by
            intro i; rw [key _ (pmf_toReal_nonneg _ _)]; ring
          simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul]
          linarith
    _ ≤ ∑ i, (w i).toReal * d i := by
        apply Finset.sum_le_sum; intro i _
        by_cases hi : w i = 0
        · simp [hi]
        · exact mul_le_mul_of_nonneg_left (hbs i hi) (pmf_toReal_nonneg _ _)


theorem div_binary_pinsker (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h0 : b = 0 → a = 0) (h1 : b = 1 → a = 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  rcases hb0.eq_or_lt with hb | hb
  · subst hb; rw [h0 rfl]; simp
  rcases hb1.eq_or_lt with hb' | hb'
  · subst hb'; rw [h1 rfl]; simp
  -- F(s)
  set c := a * Real.log a + (1 - a) * Real.log (1 - a) with hc
  let F : ℝ → ℝ := fun s => c - a * Real.log s - (1 - a) * Real.log (1 - s) - 2 * (a - s) ^ 2
  have hFa : F a = 0 := by simp only [F, hc]; ring
  have hFb : F b = a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) - 2 * (a - b) ^ 2 := by
    simp only [F, hc]
    have e1 : a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
      rcases ha0.eq_or_lt with h | h
      · rw [← h]; simp
      · rw [Real.log_div h.ne' hb.ne']; ring
    have e2 : (1 - a) * Real.log ((1 - a) / (1 - b)) =
        (1 - a) * Real.log (1 - a) - (1 - a) * Real.log (1 - b) := by
      rcases (sub_nonneg.2 ha1).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [Real.log_div h.ne' (by linarith)]; ring
    rw [e1, e2]; ring
  have hder : ∀ s, 0 < s → s < 1 →
      HasDerivAt F ((s - a) * (1 - 2 * s) ^ 2 / (s * (1 - s))) s := by
    intro s hs0 hs1
    have h1s : (1 - s) ≠ 0 := by linarith
    have dlog := Real.hasDerivAt_log hs0.ne'
    have dlog1 := ((hasDerivAt_id' s).const_sub 1).log h1s
    have dsq := ((hasDerivAt_id' s).const_sub a).pow 2
    have := (((hasDerivAt_const s c).sub (dlog.const_mul a)).sub (dlog1.const_mul (1 - a))).sub
      (dsq.const_mul 2)
    refine this.congr_deriv ?_
    field_simp
    ring
  have hcont_mid : ∀ s, 0 < s → s < 1 → ContinuousAt F s := fun s h0 h1 => (hder s h0 h1).continuousAt
  have key : 0 ≤ F b := by
    rcases lt_trichotomy a b with hab | hab | hab
    · -- monotone on [a, b]
      have hmono : MonotoneOn F (Set.Icc a b) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
        · intro s hs
          rcases ha0.eq_or_lt with h | h
          · -- a = 0
            have hs1 : s < 1 := by linarith [hs.2]
            rcases hs.1.eq_or_lt with h' | h'
            · -- s = a = 0
              have : F = fun s => c - (1 - a) * Real.log (1 - s) - 2 * (a - s) ^ 2 := by
                funext x; simp only [F, ← h]; ring
              rw [this]
              apply ContinuousAt.continuousWithinAt
              apply ContinuousAt.sub
              · apply ContinuousAt.sub continuousAt_const
                apply ContinuousAt.mul continuousAt_const
                apply ContinuousAt.log (continuousAt_const.sub continuousAt_id)
                simp only [Pi.sub_apply, id]; linarith
              · fun_prop
            · exact (hcont_mid s (by linarith) hs1).continuousWithinAt
          · exact (hcont_mid s (by linarith [hs.1]) (by linarith [hs.2])).continuousWithinAt
        · rw [interior_Icc]; intro s hs
          exact (hder s (by linarith [hs.1]) (by linarith [hs.2])).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro s hs
          rw [(hder s (by linarith [hs.1]) (by linarith [hs.2])).deriv]
          apply div_nonneg
          · exact mul_nonneg (by linarith [hs.1]) (sq_nonneg _)
          · exact mul_nonneg (by linarith [hs.1]) (by linarith [hs.2])
      have := hmono ⟨le_refl a, hab.le⟩ ⟨hab.le, le_refl b⟩ hab.le
      linarith
    · rw [← hab, hFa]
    · have hanti : AntitoneOn F (Set.Icc b a) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc b a)
        · intro s hs
          rcases (sub_nonneg.2 ha1).eq_or_lt with h | h
          · -- a = 1
            have hs0 : 0 < s := by linarith [hs.1]
            rcases hs.2.eq_or_lt with h' | h'
            · have ha : a = 1 := by linarith
              have : F = fun s => c - a * Real.log s - 2 * (a - s) ^ 2 := by
                funext x; simp only [F, ha]; ring
              rw [this]
              apply ContinuousAt.continuousWithinAt
              apply ContinuousAt.sub
              · apply ContinuousAt.sub continuousAt_const
                apply ContinuousAt.mul continuousAt_const
                exact Real.continuousAt_log hs0.ne'
              · fun_prop
            · exact (hcont_mid s hs0 (by linarith)).continuousWithinAt
          · exact (hcont_mid s (by linarith [hs.1]) (by linarith [hs.2])).continuousWithinAt
        · rw [interior_Icc]; intro s hs
          exact (hder s (by linarith [hs.1]) (by linarith [hs.2])).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro s hs
          rw [(hder s (by linarith [hs.1]) (by linarith [hs.2])).deriv]
          apply div_nonpos_of_nonpos_of_nonneg
          · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (sq_nonneg _)
          · exact mul_nonneg (by linarith [hs.1]) (by linarith [hs.2])
      have := hanti ⟨le_refl b, hab.le⟩ ⟨hab.le, le_refl a⟩ hab.le
      linarith
  linarith

/-- Pinsker's inequality (Fact 2.3) in bits. -/
theorem pinsker (q p : PMF Ω) (d : ℝ) (h : divergence q p ≤ (d : EReal)) :
    tv q p ≤ Real.sqrt (Real.log 2 / 2 * d) := by
  classical
  have hac : ∀ z, p z = 0 → q z = 0 := by
    intro z hz; by_contra hq
    rw [divergence_eq_top _ _ ⟨z, hq, hz⟩] at h
    exact absurd h (not_le.2 (EReal.coe_lt_top _))
  let f : Ω → Bool := fun z => decide ((p z).toReal ≤ (q z).toReal)
  have hm := (divergence_map_le q p f).trans h
  have hacm : ∀ x, (p.map f) x = 0 → (q.map f) x = 0 := by
    intro x hx; by_contra hq
    rw [divergence_eq_top _ _ ⟨x, hq, hx⟩] at hm
    exact absurd hm (not_le.2 (EReal.coe_lt_top _))
  rw [divergence_eq_divSum _ _ hacm, EReal.coe_le_coe_iff, div_divSum_eq] at hm
  set a := ((q.map f) true).toReal with ha
  set b := ((p.map f) true).toReal with hb
  have hqs := pmf_sum_toReal (q.map f)
  have hps := pmf_sum_toReal (p.map f)
  rw [Fintype.sum_bool] at hqs hps
  have hqf : ((q.map f) false).toReal = 1 - a := by linarith
  have hpf : ((p.map f) false).toReal = 1 - b := by linarith
  rw [Fintype.sum_bool, hqf, hpf] at hm
  have hacR := div_toReal_ac hacm
  have ha0 : 0 ≤ a := pmf_toReal_nonneg _ _
  have hb0 : 0 ≤ b := pmf_toReal_nonneg _ _
  have ha1 : a ≤ 1 := pmf_toReal_le_one _ _
  have hb1 : b ≤ 1 := pmf_toReal_le_one _ _
  have hbin := div_binary_pinsker a b ha0 ha1 hb0 hb1 (hacR true)
    (fun h1 => by have := hacR false (by rw [hpf, h1]; ring); rw [hqf] at this; linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hl2, ← ha, ← hb] at hm
  -- tv = a - b
  have htv : tv q p = a - b := by
    rw [div_tv_def, ha, hb, map_apply_toReal, map_apply_toReal, ← Finset.sum_sub_distrib]
    have hs : ∑ z, ((q z).toReal - (p z).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, pmf_sum_toReal, pmf_sum_toReal]; ring
    have : ∀ z, |(q z).toReal - (p z).toReal| =
        2 * ((if f z = true then (q z).toReal else 0) - if f z = true then (p z).toReal else 0) -
          ((q z).toReal - (p z).toReal) := by
      intro z
      by_cases hz : (p z).toReal ≤ (q z).toReal
      · have : f z = true := by simp [f, hz]
        rw [if_pos this, if_pos this, abs_of_nonneg (by linarith)]; ring
      · have : f z ≠ true := by simp [f, hz]
        rw [if_neg this, if_neg this, abs_of_neg (by linarith)]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
    ring
  rw [htv]
  have hab : 0 ≤ a - b := by rw [← htv]; exact tv_nonneg _ _
  rw [← Real.sqrt_sq hab]
  apply Real.sqrt_le_sqrt
  nlinarith


end Divergence

section BinaryEntropy

theorem binaryEntropy_eq (t : ℝ) : WildeQIT.binaryEntropy t = Real.binEntropy t / Real.log 2 := by
  unfold WildeQIT.binaryEntropy Real.binEntropy
  simp only [Real.logb, Real.log_inv]
  ring

theorem binaryEntropy_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ WildeQIT.binaryEntropy t := by
  rw [binaryEntropy_eq]
  exact div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_pos (by norm_num)).le

theorem binaryEntropy_le_one (t : ℝ) : WildeQIT.binaryEntropy t ≤ 1 := by
  rw [binaryEntropy_eq, div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

theorem binaryEntropy_monotoneOn : MonotoneOn WildeQIT.binaryEntropy (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  have h2 : (Set.Icc (0:ℝ) (1 / 2)) = Set.Icc 0 2⁻¹ := by norm_num
  rw [h2] at ha hb
  rw [binaryEntropy_eq, binaryEntropy_eq]
  exact div_le_div_of_nonneg_right (Real.binEntropy_strictMonoOn.monotoneOn ha hb hab)
    (Real.log_pos (by norm_num)).le

private theorem div_log_le_div_e {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / Real.exp 1 := by
  have he := Real.exp_pos 1
  have := Real.log_le_sub_one_of_pos (div_pos hy he)
  rw [Real.log_div hy.ne' he.ne', Real.log_exp] at this
  linarith

theorem binaryEntropy_le_three_sqrt {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    WildeQIT.binaryEntropy t ≤ 3 * Real.sqrt t := by
  rw [binaryEntropy_eq]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases h0.eq_or_lt with rfl | ht0
  · simp
  rcases h1.eq_or_lt with rfl | ht1
  · simp
  rw [div_le_iff₀ hl2]
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt h0
  -- term 1: t * log t⁻¹ ≤ (2/e) √t
  have hA : t * Real.log t⁻¹ ≤ 2 / Real.exp 1 * Real.sqrt t := by
    have hy : 0 < (Real.sqrt t)⁻¹ := inv_pos.2 hs
    have h := div_log_le_div_e hy
    have hlog : Real.log t⁻¹ = 2 * Real.log (Real.sqrt t)⁻¹ := by
      rw [Real.log_inv, Real.log_inv, Real.log_sqrt h0]; ring
    rw [hlog]
    have he := Real.exp_pos 1
    have : t * (2 * Real.log (Real.sqrt t)⁻¹) ≤ t * (2 * ((Real.sqrt t)⁻¹ / Real.exp 1)) := by
      apply mul_le_mul_of_nonneg_left _ h0; linarith
    refine this.trans (le_of_eq ?_)
    rw [show t * (2 * ((Real.sqrt t)⁻¹ / Real.exp 1)) = 2 / Real.exp 1 * (t / Real.sqrt t) by ring,
      Real.div_sqrt]
  -- term 2: (1-t) log (1-t)⁻¹ ≤ t
  have hB : (1 - t) * Real.log (1 - t)⁻¹ ≤ t := by
    have h1t : 0 < 1 - t := by linarith
    have := Real.log_le_sub_one_of_pos (inv_pos.2 h1t)
    have : (1 - t) * Real.log (1 - t)⁻¹ ≤ (1 - t) * ((1 - t)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left this h1t.le
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have htle : t ≤ Real.sqrt t := by
    have := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_one] at this
    nlinarith
  have he : (2.7 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hl : (0.6931 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h2e : 2 / Real.exp 1 ≤ 2 / 2.7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) he.le
  unfold Real.binEntropy
  nlinarith
end BinaryEntropy

end CommThresholdPR.StrongConverse


