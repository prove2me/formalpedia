-- Prove2me | solution 1 for HumanAIProd.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:59:25.633756+00:00
-- url     : https://prove2.me/submissions/d0ef0f53-1908-4074-ac09-cf738f87f1ff

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model
import Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy

namespace HumanAIProd

open Set Filter

/-- The set of maximizers over `[0, ∞)`. -/
def maxSet (f : ℝ → ℝ) : Set ℝ := {e : ℝ | 0 ≤ e ∧ ∀ e' : ℝ, 0 ≤ e' → f e' ≤ f e}

theorem hap_lm_spec {f : ℝ → ℝ} (hc : Continuous f) {R : ℝ}
    (hR : ∀ x, R ≤ x → f x < f 0) :
    largestMaximizer f ∈ maxSet f ∧ ∀ m ∈ maxSet f, m ≤ largestMaximizer f := by
  set K := Icc (0:ℝ) (max R 0) with hK
  have hKc : IsCompact K := isCompact_Icc
  have hKne : K.Nonempty := ⟨0, le_refl _, le_max_right _ _⟩
  obtain ⟨x0, hx0K, hx0⟩ := hKc.exists_isMaxOn hKne hc.continuousOn
  have h0K : (0:ℝ) ∈ K := ⟨le_refl _, le_max_right _ _⟩
  have hx0M : x0 ∈ maxSet f := by
    refine ⟨hx0K.1, fun e' he' => ?_⟩
    by_cases h : e' ≤ max R 0
    · exact hx0 ⟨he', h⟩
    · have : R ≤ e' := by linarith [le_max_left R 0]
      exact le_trans (le_of_lt (hR e' this)) (hx0 h0K)
  have hMsub : maxSet f ⊆ K := by
    intro m hm
    refine ⟨hm.1, ?_⟩
    by_contra h
    push Not at h
    have := hR m (by linarith [le_max_left R 0])
    linarith [hm.2 0 (le_refl _)]
  have hbdd : BddAbove (maxSet f) := ⟨max R 0, fun m hm => (hMsub hm).2⟩
  have hMeq : maxSet f = Ici 0 ∩ f ⁻¹' (Ici (f x0)) := by
    ext e; constructor
    · intro he; exact ⟨he.1, he.2 x0 hx0M.1⟩
    · rintro ⟨he0, he1⟩
      exact ⟨he0, fun e' he' => le_trans (hx0M.2 e' he') he1⟩
  have hclosed : IsClosed (maxSet f) := by
    rw [hMeq]; exact isClosed_Ici.inter (isClosed_Ici.preimage hc)
  have hmem : sSup (maxSet f) ∈ maxSet f := hclosed.csSup_mem ⟨x0, hx0M⟩ hbdd
  exact ⟨hmem, fun m hm => le_csSup hbdd hm⟩

/-- If `M` is exactly characterized: `e0 ∈ maxSet f` and every maximizer is `≤ e0`, then
`largestMaximizer f = e0`. -/
theorem hap_lm_eq {f : ℝ → ℝ} {e0 : ℝ} (he0 : e0 ∈ maxSet f)
    (hle : ∀ m ∈ maxSet f, m ≤ e0) : largestMaximizer f = e0 := by
  have hbdd : BddAbove (maxSet f) := ⟨e0, hle⟩
  apply le_antisymm
  · exact csSup_le ⟨e0, he0⟩ hle
  · exact le_csSup hbdd he0

theorem hap_xstar_spec {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) :
    xstar p γ ∈ maxSet (fun x => p x - γ * x) ∧
      ∀ m ∈ maxSet (fun x => p x - γ * x), m ≤ xstar p γ := by
  obtain ⟨c, hcγ, hev⟩ := hp.growth
  obtain ⟨R0, hR0⟩ := eventually_atTop.1 hev
  apply hap_lm_spec (hp.diff.continuous.sub (continuous_const.mul continuous_id)) (R := max R0 1)
  intro x hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have := hR0 x (le_trans (le_max_left _ _) hx)
  have h0 := hp.nonneg 0 (le_refl _)
  show p x - γ * x < p 0 - γ * 0
  nlinarith

theorem hap_xstar_nonneg {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) : 0 ≤ xstar p γ :=
  (hap_xstar_spec hp).1.1

/-- A concave function on `[0, ∞)` that is maximized at `x0 ≥ 0` is nonincreasing on `[x0, ∞)`;
strict version: if `x0 < y < z` and `g z < g x0` then `g z < g y`. -/
theorem hap_concave_strict {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici 0) g) {x0 y z : ℝ}
    (hx0 : 0 ≤ x0) (hxy : x0 < y) (hyz : y < z) (hz : g z < g x0) : g z < g y := by
  have hz0 : 0 ≤ z := by linarith
  set t := (z - y) / (z - x0) with ht
  have hzx : 0 < z - x0 := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hzx
  have ht1 : t < 1 := by rw [div_lt_one hzx]; linarith
  have htm : t * (z - x0) = z - y := by rw [ht]; field_simp
  have hyeq : t * x0 + (1 - t) * z = y := by linear_combination -htm
  have := hg.2 (show x0 ∈ Ici (0:ℝ) from hx0) (show z ∈ Ici (0:ℝ) from hz0) ht0.le
    (show (0:ℝ) ≤ 1 - t by linarith) (show t + (1 - t) = 1 by ring)
  simp only [smul_eq_mul] at this
  rw [hyeq] at this
  nlinarith

end HumanAIProd

namespace HumanAIProd

open Set Filter

/-- Shifting a concave function and subtracting a linear term keeps it concave. -/
theorem hap_concave_shift {p : ℝ → ℝ} (hp : ConcaveOn ℝ (Ici 0) p) (H c : ℝ) (hH : 0 ≤ H) :
    ConcaveOn ℝ (Ici 0) (fun e => p (e + H) - c * e) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : x + H ∈ Ici (0:ℝ) := by simp only [mem_Ici] at hx ⊢; linarith
  have hy' : y + H ∈ Ici (0:ℝ) := by simp only [mem_Ici] at hy ⊢; linarith
  have h1 := hp.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  have he : a * (x + H) + b * (y + H) = a * x + b * y + H := by
    rw [← sub_eq_zero]; linear_combination H * hab
  rw [he] at h1
  nlinarith

/-- Proposition 2.3, effort part, for a fixed offset `H = h(s, a) ≥ 0`. -/
theorem hap_effort_basic {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) {H : ℝ} (hH : 0 ≤ H) :
    largestMaximizer (fun e => p (e + H) - γ * e) = max (xstar p γ - H) 0 := by
  obtain ⟨hxM, hxle⟩ := hap_xstar_spec hp
  set xs := xstar p γ with hxs
  have hgc : ConcaveOn ℝ (Ici 0) (fun x => p x - γ * x) := by
    simpa using hap_concave_shift hp.concave 0 γ (le_refl 0)
  rcases le_or_gt H xs with hle | hlt
  · rw [max_eq_left (by linarith)]
    apply hap_lm_eq
    · refine ⟨by linarith, fun e' he' => ?_⟩
      have := hxM.2 (e' + H) (by linarith)
      simp only [sub_add_cancel]
      linarith
    · intro m hm
      have hmM : m + H ∈ maxSet (fun x => p x - γ * x) := by
        refine ⟨by linarith [hm.1], fun x hx => ?_⟩
        simp only
        rcases le_or_gt H x with hHx | hxH
        · have := hm.2 (x - H) (by linarith)
          simp only [sub_add_cancel] at this
          linarith
        · have h1 := hxM.2 x hx
          have h2 := hm.2 (xs - H) (by linarith)
          simp only [sub_add_cancel] at h2 h1
          linarith
      linarith [hxle _ hmM]
  · rw [max_eq_right (by linarith)]
    apply hap_lm_eq
    · refine ⟨le_refl 0, fun e' he' => ?_⟩
      simp only [zero_add, mul_zero, sub_zero]
      rcases eq_or_lt_of_le he' with h0 | hpos
      · subst h0; simp
      · have hz : (fun x => p x - γ * x) (e' + H) ≤ (fun x => p x - γ * x) xs :=
          hxM.2 _ (by linarith)
        rcases eq_or_lt_of_le hz with heq | hlt2
        · -- `e' + H` is a maximizer larger than `xs`: impossible
          have hmM : e' + H ∈ maxSet (fun x => p x - γ * x) :=
            ⟨by linarith, fun x hx => by rw [heq]; exact hxM.2 x hx⟩
          linarith [hxle _ hmM]
        · have := hap_concave_strict hgc hxM.1 hlt (show H < e' + H by linarith) hlt2
          linarith
    · intro m hm
      by_contra hpos
      push Not at hpos
      have hz : (fun x => p x - γ * x) (m + H) ≤ (fun x => p x - γ * x) xs :=
        hxM.2 _ (by linarith)
      rcases eq_or_lt_of_le hz with heq | hlt2
      · have hmM : m + H ∈ maxSet (fun x => p x - γ * x) :=
          ⟨by linarith, fun x hx => by rw [heq]; exact hxM.2 x hx⟩
        linarith [hxle _ hmM]
      · have := hap_concave_strict hgc hxM.1 hlt (show H < m + H by linarith) hlt2
        have h0 := hm.2 0 (le_refl 0)
        simp only [zero_add, mul_zero, sub_zero] at this h0
        linarith

end HumanAIProd

namespace HumanAIProd

open Set

theorem hap_lm_of_strictAnti {f : ℝ → ℝ} (hf : StrictAntiOn f (Ici 0)) :
    largestMaximizer f = 0 := by
  apply hap_lm_eq
  · refine ⟨le_refl 0, fun e' he' => hf.antitoneOn (show (0:ℝ) ∈ Ici (0:ℝ) from mem_Ici.2 (le_refl (0:ℝ))) he' he'⟩
  · intro m hm
    by_contra h
    push Not at h
    have := hf (show (0:ℝ) ∈ Ici (0:ℝ) from mem_Ici.2 (le_refl (0:ℝ))) (show m ∈ Ici (0:ℝ) from hm.1) h
    linarith [hm.2 0 (le_refl 0)]

theorem hap_maxSet_ge {f : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y) (hf : StrictMonoOn f (Icc 0 y))
    {m : ℝ} (hm : m ∈ maxSet f) : y ≤ m := by
  by_contra h
  push Not at h
  have := hf ⟨hm.1, h.le⟩ ⟨hy, le_refl y⟩ h
  linarith [hm.2 y hy]

end HumanAIProd

namespace HumanAIProd

open Set Finset

theorem hap_lm_nonneg (f : ℝ → ℝ) : 0 ≤ largestMaximizer f :=
  Real.sSup_nonneg (fun _ hx => hx.1)

theorem hap_skill_mono {N : ℕ} {s : ℕ → ℝ} (hS : IsSkillSet N s) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i ≤ j) (hj : j ≤ N) : s i ≤ s j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ n hin ih =>
    exact le_trans (ih (by omega)) (le_of_lt (hS.2.2 n (by omega) (by omega)))

theorem hap_skill_strict {N : ℕ} {s : ℕ → ℝ} (hS : IsSkillSet N s) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ N) : s i < s j :=
  lt_of_lt_of_le (hS.2.2 i hi (by omega)) (hap_skill_mono hS (by omega) hij hj)

theorem hap_skill_nonneg {N : ℕ} {s : ℕ → ℝ} (hS : IsSkillSet N s) {i : ℕ} (hi : 1 ≤ i)
    (hiN : i ≤ N) : 0 ≤ s i :=
  le_trans hS.2.1 (hap_skill_mono hS (le_refl 1) hi hiN)

/-- The denominator of the stationary distribution. -/
noncomputable def statDen (N : ℕ) (r : ℕ → ℝ) (μ : ℝ) : ℝ :=
  ∑ j ∈ Icc 1 N, ∏ i ∈ Ico 1 j, r i / μ

theorem stationary_eq (N : ℕ) (r : ℕ → ℝ) (μ : ℝ) (k : ℕ) :
    stationary N r μ k = (∏ i ∈ Ico 1 k, r i / μ) / statDen N r μ := rfl

theorem statDen_ge_one {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 0 ≤ r i) : 1 ≤ statDen N r μ := by
  unfold statDen
  rw [Finset.Icc_eq_cons_Ioc hN, Finset.sum_cons]
  simp only [Finset.Ico_self, Finset.prod_empty]
  have : 0 ≤ ∑ j ∈ Ioc 1 N, ∏ i ∈ Ico 1 j, r i / μ :=
    Finset.sum_nonneg (fun j _ => Finset.prod_nonneg (fun i _ => div_nonneg (hr i) hμ.le))
  linarith

theorem stationary_nonneg {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 0 ≤ r i) (k : ℕ) : 0 ≤ stationary N r μ k := by
  rw [stationary_eq]
  exact div_nonneg (Finset.prod_nonneg (fun i _ => div_nonneg (hr i) hμ.le))
    (le_trans zero_le_one (statDen_ge_one hN hμ hr))

theorem stationary_le_prod {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 0 ≤ r i) (k : ℕ) : stationary N r μ k ≤ ∏ i ∈ Ico 1 k, r i / μ := by
  rw [stationary_eq]
  exact div_le_self (Finset.prod_nonneg (fun i _ => div_nonneg (hr i) hμ.le))
    (statDen_ge_one hN hμ hr)

end HumanAIProd

namespace HumanAIProd

open Set Finset

theorem stationary_succ (N : ℕ) (r : ℕ → ℝ) (μ : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    stationary N r μ (i + 1) = stationary N r μ i * (r i / μ) := by
  rw [stationary_eq, stationary_eq, Finset.prod_Ico_succ_top hi]
  ring

theorem stationary_pos {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 0 < r i) (k : ℕ) : 0 < stationary N r μ k := by
  rw [stationary_eq]
  exact div_pos (Finset.prod_pos (fun i _ => div_pos (hr i) hμ))
    (lt_of_lt_of_le zero_lt_one (statDen_ge_one hN hμ (fun i => (hr i).le)))

theorem statDen_ge_one' {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 1 ≤ i → i < N → 0 ≤ r i) : 1 ≤ statDen N r μ := by
  unfold statDen
  rw [Finset.Icc_eq_cons_Ioc hN, Finset.sum_cons]
  simp only [Finset.Ico_self, Finset.prod_empty]
  have : 0 ≤ ∑ j ∈ Ioc 1 N, ∏ i ∈ Ico 1 j, r i / μ := by
    apply Finset.sum_nonneg
    intro j hj
    rw [Finset.mem_Ioc] at hj
    apply Finset.prod_nonneg
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact div_nonneg (hr i hi.1 (by omega)) hμ.le
  linarith

theorem stationary_pos' {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 1 ≤ i → i < N → 0 < r i) {k : ℕ} (hk : k ≤ N) : 0 < stationary N r μ k := by
  rw [stationary_eq]
  apply div_pos
  · apply Finset.prod_pos
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact div_pos (hr i hi.1 (by omega)) hμ
  · exact lt_of_lt_of_le zero_lt_one (statDen_ge_one' hN hμ (fun i h1 h2 => (hr i h1 h2).le))

/-- A distribution whose consecutive ratios `r_i/μ` are first `≥ 1` then `< 1` along an
antitone sequence of rates is unimodal. -/
theorem unimodal_of_antitone_rates {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 1 ≤ i → i < N → 0 < r i) (hanti : ∀ i j, 1 ≤ i → i ≤ j → j < N → r j ≤ r i) :
    IsUnimodal N (stationary N r μ) := by
  classical
  have hex : ∃ k, 1 ≤ k ∧ (N ≤ k ∨ r k < μ) := ⟨N, hN, Or.inl (le_refl N)⟩
  set k := Nat.find hex with hk
  have hkspec := Nat.find_spec hex
  have hkmin : ∀ m, m < k → ¬ (1 ≤ m ∧ (N ≤ m ∨ r m < μ)) := fun m hm => Nat.find_min hex hm
  have hkN : k ≤ N := Nat.find_min' hex ⟨hN, Or.inl (le_refl N)⟩
  refine ⟨k, Finset.mem_Icc.2 ⟨hkspec.1, hkN⟩, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_Ico] at hi
    have hni := hkmin i hi.2
    have hri : μ ≤ r i := by
      by_contra h; push Not at h
      exact hni ⟨hi.1, Or.inr h⟩
    rw [stationary_succ N r μ hi.1]
    have h0 := stationary_pos' hN hμ hr (k := i) (by omega)
    have : 1 ≤ r i / μ := by rw [le_div_iff₀ hμ]; linarith
    nlinarith
  · intro i hi
    rw [Finset.mem_Ico] at hi
    rcases hkspec.2 with h | h
    · omega
    have hri : r i < μ := lt_of_le_of_lt (hanti k i hkspec.1 hi.1 hi.2) h
    rw [stationary_succ N r μ (le_trans hkspec.1 hi.1)]
    have h0 := stationary_pos' hN hμ hr (k := i) (by omega)
    have : r i / μ ≤ 1 := by rw [div_le_iff₀ hμ]; linarith
    nlinarith

/-- Three states with ratios `< 1` then `> 1` give a multimodal distribution. -/
theorem multimodal_three {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ) (hr : ∀ i, 1 ≤ i → i < 3 → 0 < r i)
    (h1 : r 1 < μ) (h2 : μ < r 2) : IsMultimodal 3 (stationary 3 r μ) := by
  have p1 := stationary_pos' (by norm_num : 1 ≤ 3) hμ hr (k := 1) (by norm_num)
  have p2 := stationary_pos' (by norm_num : 1 ≤ 3) hμ hr (k := 2) (by norm_num)
  have e2 := stationary_succ 3 r μ (by norm_num : 1 ≤ 1)
  have e3 := stationary_succ 3 r μ (by norm_num : 1 ≤ 2)
  have q1 : r 1 / μ < 1 := by rw [div_lt_iff₀ hμ]; linarith
  have q2 : 1 < r 2 / μ := by rw [lt_div_iff₀ hμ]; linarith
  have d12 : stationary 3 r μ 2 < stationary 3 r μ 1 := by
    rw [show (2:ℕ) = 1 + 1 from rfl, e2]; nlinarith
  have d23 : stationary 3 r μ 2 < stationary 3 r μ 3 := by
    rw [show (3:ℕ) = 2 + 1 from rfl, e3]; nlinarith
  rintro ⟨k, hk, hup, hdown⟩
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk1, hk3⟩ := hk
  interval_cases k
  · have := hdown 2 (by decide); linarith
  · have := hup 1 (by decide); linarith
  · have := hup 1 (by decide); linarith

end HumanAIProd

namespace HumanAIProd

open Set Filter Topology

/-- If `u(e) ≤ u(e₀)` on `[0, e₀]` and `u(e) < u(e₀)` for `e > e₀`, the largest maximizer is `e₀`. -/
theorem hap_lm_eq_of {u : ℝ → ℝ} {e0 : ℝ} (he0 : 0 ≤ e0) (hle : ∀ e, 0 ≤ e → e ≤ e0 → u e ≤ u e0)
    (hlt : ∀ e, e0 < e → u e < u e0) : largestMaximizer u = e0 := by
  apply hap_lm_eq
  · refine ⟨he0, fun e he => ?_⟩
    rcases le_or_gt e e0 with h | h
    · exact hle e he h
    · exact (hlt e h).le
  · intro m hm
    by_contra h; push Not at h
    have := hlt m h
    linarith [hm.2 e0 he0]

section minlin

variable {β : ℝ}

theorem minlin_le_one (β x : ℝ) : min 1 (β * x) ≤ 1 := min_le_left _ _

theorem minlin_le_lin (β x : ℝ) : min 1 (β * x) ≤ β * x := min_le_right _ _

theorem minlin_eq_one (hβ : 0 < β) {x : ℝ} (hx : 1 / β ≤ x) : min 1 (β * x) = 1 := by
  apply min_eq_left
  rw [div_le_iff₀ hβ] at hx; linarith

theorem minlin_eq_lin (hβ : 0 < β) {x : ℝ} (hx : x ≤ 1 / β) : min 1 (β * x) = β * x := by
  apply min_eq_right
  rw [le_div_iff₀ hβ] at hx; linarith

theorem minlin_lip (hβ : 0 < β) {x y : ℝ} (hxy : x ≤ y) :
    min 1 (β * y) - min 1 (β * x) ≤ β * (y - x) := by
  rcases le_total 1 (β * x) with h | h
  · rw [min_eq_left h, min_eq_left (by nlinarith)]; nlinarith
  · rw [min_eq_right h]
    have := min_le_right 1 (β * y)
    linarith

end minlin

/-- Lemma 4.5, effort part: for `p(x) = min(1, βx)` and `h(s, a) = s + a`. -/
theorem lit_effort {β γ : ℝ} (hγ : 0 < γ) (hβ : γ < β) {s abar q : ℝ} (hs : 0 ≤ s)
    (ha : 0 ≤ abar) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    effort (fun x => min 1 (β * x)) (fun s a => s + a) γ s abar q =
      if q ≤ (β - γ) / β then max (1 / β - s) 0 else max (1 / β - s - abar) 0 := by
  have hβ0 : 0 < β := by linarith
  have hT : β * (1 / β) = 1 := by field_simp
  unfold effort
  split_ifs with hq
  · have hqβ : γ ≤ (1 - q) * β := by
      rw [le_div_iff₀ hβ0] at hq; linarith
    apply hap_lm_eq_of (le_max_right _ _)
    · intro e he hee0
      -- only when `e₀ = 1/β − s > 0`
      rcases le_total (1 / β - s) 0 with h0 | h0
      · rw [max_eq_right h0] at hee0 ⊢
        have : e = 0 := le_antisymm hee0 he
        rw [this]
      · rw [max_eq_left h0] at hee0 ⊢
        simp only
        rw [minlin_eq_one hβ0 (show 1 / β ≤ 1 / β - s + (s + abar) by linarith),
          minlin_eq_one hβ0 (show 1 / β ≤ 1 / β - s + (s + 0) by linarith)]
        have h1 := minlin_le_one β (e + (s + abar))
        have h2 := minlin_le_lin β (e + (s + 0))
        have ht : 0 ≤ 1 / β - s - e := by linarith
        have h3 : (1 - q) * min 1 (β * (e + (s + 0))) ≤ (1 - q) * (β * (e + (s + 0))) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
        have h4 : q * min 1 (β * (e + (s + abar))) ≤ q * 1 := mul_le_mul_of_nonneg_left h1 hq0
        nlinarith [mul_nonneg ht (sub_nonneg.2 hqβ)]
    · intro e he
      have hsT : 1 / β ≤ e + (s + 0) := by
        have := le_max_left (1 / β - s) 0; linarith
      simp only
      rw [minlin_eq_one hβ0 hsT, minlin_eq_one hβ0 (by linarith : 1 / β ≤ e + (s + abar))]
      have hm0 : 0 ≤ max (1 / β - s) 0 := le_max_right _ _
      rw [minlin_eq_one hβ0 (show 1 / β ≤ max (1 / β - s) 0 + (s + 0) by
          have := le_max_left (1 / β - s) 0; linarith),
        minlin_eq_one hβ0 (show 1 / β ≤ max (1 / β - s) 0 + (s + abar) by
          have := le_max_left (1 / β - s) 0; linarith)]
      nlinarith
  · push Not at hq
    have hqβ : (1 - q) * β < γ := by
      rw [div_lt_iff₀ hβ0] at hq; linarith
    set e0 := max (1 / β - s - abar) 0 with he0
    have he00 : 0 ≤ e0 := le_max_right _ _
    have hTa : 1 / β ≤ e0 + (s + abar) := by have := le_max_left (1 / β - s - abar) 0; linarith
    apply hap_lm_eq_of he00
    · intro e he hee0
      rcases le_total (1 / β - s - abar) 0 with h0 | h0
      · have he0z : e0 = 0 := by rw [he0]; exact max_eq_right h0
        rw [he0z] at hee0
        have : e = 0 := le_antisymm hee0 he
        rw [this, he0z]
      · have he0e : e0 = 1 / β - s - abar := max_eq_left h0
        simp only
        rw [minlin_eq_lin hβ0 (show e + (s + abar) ≤ 1 / β by linarith),
          minlin_eq_lin hβ0 (show e + (s + 0) ≤ 1 / β by linarith),
          minlin_eq_lin hβ0 (show e0 + (s + abar) ≤ 1 / β by linarith),
          minlin_eq_lin hβ0 (show e0 + (s + 0) ≤ 1 / β by linarith)]
        have : 0 ≤ e0 - e := by linarith
        nlinarith [mul_nonneg this (sub_nonneg.2 hβ.le)]
    · intro e he
      simp only
      have h1 : min 1 (β * (e + (s + abar))) ≤ min 1 (β * (e0 + (s + abar))) := by
        rw [minlin_eq_one hβ0 hTa]; exact minlin_le_one β _
      have h2 := minlin_lip hβ0 (show e0 + (s + 0) ≤ e + (s + 0) by linarith)
      have h3 : q * min 1 (β * (e + (s + abar))) ≤ q * min 1 (β * (e0 + (s + abar))) :=
        mul_le_mul_of_nonneg_left h1 hq0
      have h4 : (1 - q) * (min 1 (β * (e + (s + 0))) - min 1 (β * (e0 + (s + 0)))) ≤
          (1 - q) * (β * (e + (s + 0) - (e0 + (s + 0)))) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have h5 : 0 < e - e0 := by linarith
      nlinarith [mul_pos h5 (sub_pos.2 hqβ)]

end HumanAIProd

namespace HumanAIProd

open Set

theorem effortV_nonneg (p : ℝ → ℝ) (γ : ℝ) {v : ℝ → ℝ} {s abar q : ℝ} (hv : 1 / 2 ≤ v s ∧ v s ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ effortV p γ v s abar q := by
  unfold effortV sigA sig0 effort
  have h1 := hap_lm_nonneg (fun e => postA v q s * p (e + (fun s a => s + a) s abar) +
    (1 - postA v q s) * p (e + (fun s a => s + a) s 0) - γ * e)
  have h2 := hap_lm_nonneg (fun e => post0 v q s * p (e + (fun s a => s + a) s abar) +
    (1 - post0 v q s) * p (e + (fun s a => s + a) s 0) - γ * e)
  have hq' : 0 ≤ 1 - q := by linarith
  have hv' : 0 ≤ 1 - v s := by linarith
  have hv0 : 0 ≤ v s := by linarith
  have h3 : 0 ≤ q * v s + (1 - q) * (1 - v s) :=
    add_nonneg (mul_nonneg hq0 hv0) (mul_nonneg hq' hv')
  have h4 : 0 ≤ q * (1 - v s) + (1 - q) * v s :=
    add_nonneg (mul_nonneg hq0 hv') (mul_nonneg hq' hv0)
  exact add_nonneg (mul_nonneg h3 h1) (mul_nonneg h4 h2)

/-- Lemma 5.5 core. -/
theorem lit_unimodal (p : ℝ → ℝ) (γ : ℝ) (v lam : ℝ → ℝ) (abar q : ℝ)
    (hv : ∀ s, 0 ≤ s → 1 / 2 ≤ v s ∧ v s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hlam : ∀ e, 0 ≤ e → 0 < lam e) (hlam' : StrictMonoOn lam (Ici 0))
    (hdec : AntitoneOn (fun s => effortV p γ v s abar q) (Ici 0)) :
    ∀ μ : ℝ, 0 < μ → ∀ (N : ℕ) (s : ℕ → ℝ), IsSkillSet N s →
      IsUnimodal N (piV p γ v lam μ abar q N s) := by
  intro μ hμ N s hS
  unfold piV
  have hsn : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ s i := fun i hi hiN => hap_skill_nonneg hS hi hiN
  have he0 : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ effortV p γ v (s i) abar q := fun i hi hiN =>
    effortV_nonneg p γ (hv _ (hsn i hi hiN)) hq0 hq1
  apply unimodal_of_antitone_rates hS.1 hμ
  · intro i hi hiN; exact hlam _ (he0 i hi hiN.le)
  · intro i j hi hij hjN
    apply hlam'.monotoneOn (mem_Ici.2 (he0 j (by omega) hjN.le)) (mem_Ici.2 (he0 i hi (by omega)))
    exact hdec (mem_Ici.2 (hsn i hi (by omega))) (mem_Ici.2 (hsn j (by omega) hjN.le))
      (hap_skill_mono hS hi hij hjN.le)

/-- Lemma 5.6 core: an effort that is not antitone gives a multimodal steady state. -/
theorem lit_multimodal (p : ℝ → ℝ) (γ : ℝ) (v lam : ℝ → ℝ) (abar q : ℝ)
    (hv : ∀ s, 0 ≤ s → 1 / 2 ≤ v s ∧ v s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hlam : ∀ e, 0 ≤ e → 0 < lam e) (hlam' : StrictMonoOn lam (Ici 0))
    (hna : ¬ AntitoneOn (fun s => effortV p γ v s abar q) (Ici 0)) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ (N : ℕ) (s : ℕ → ℝ), IsSkillSet N s ∧
      IsMultimodal N (piV p γ v lam μ abar q N s) := by
  unfold AntitoneOn at hna
  push Not at hna
  obtain ⟨a, ha, b, hb, hab, hlt⟩ := hna
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have hab' : a < b := by
    rcases eq_or_lt_of_le hab with h | h
    · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h
  have hea := effortV_nonneg p γ (hv a ha0) hq0 hq1 (abar := abar)
  have heb := effortV_nonneg p γ (hv b hb0) hq0 hq1 (abar := abar)
  have hl := hlam' (mem_Ici.2 hea) (mem_Ici.2 heb) hlt
  set μ := (lam (effortV p γ v a abar q) + lam (effortV p γ v b abar q)) / 2 with hμ
  have hμ0 : 0 < μ := by have := hlam _ hea; have := hlam _ heb; rw [hμ]; positivity
  set s : ℕ → ℝ := fun k => if k = 1 then a else if k = 2 then b else b + 1 with hs
  refine ⟨μ, hμ0, 3, s, ⟨by norm_num, by simp [hs, ha0], ?_⟩, ?_⟩
  · intro i hi hi3
    interval_cases i
    · simp [hs, hab']
    · simp [hs]
  · unfold piV
    apply multimodal_three hμ0
    · intro i hi hi3
      interval_cases i
      · simp only [hs]; exact hlam _ (by simpa using hea)
      · simp only [hs]; exact hlam _ (by simpa using heb)
    · simp only [hs, if_pos rfl]; rw [hμ]; linarith
    · simp only [hs]; norm_num; rw [hμ]; linarith

end HumanAIProd

namespace HumanAIProd

open Set Filter Topology

noncomputable def litA (β s : ℝ) : ℝ := max (1 / β - s) 0
noncomputable def litB (β abar s : ℝ) : ℝ := max (1 / β - s - abar) 0
def litW (v : ℝ → ℝ) (q s : ℝ) : ℝ := (1 - 2 * q) * v s + q
noncomputable def litLo (β : ℝ) (v : ℝ → ℝ) (q abar s : ℝ) : ℝ :=
  litB β abar s + litW v q s * (litA β s - litB β abar s)

section

variable {β γ q : ℝ} {v : ℝ → ℝ}

theorem Kconst_pos (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) : 0 < Kconst β γ q := by
  unfold Kconst
  have : 0 < 1 - q := by linarith
  have : 0 < β - γ := by linarith
  positivity

theorem inv_K1_eq (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) :
    1 / (Kconst β γ q + 1) = (1 - q) * (β - γ) / (q * γ + (1 - q) * (β - γ)) := by
  unfold Kconst
  have : 0 < 1 - q := by linarith
  have : 0 < β - γ := by linarith
  field_simp

theorem K_K1_eq (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) :
    Kconst β γ q / (Kconst β γ q + 1) = q * γ / (q * γ + (1 - q) * (β - γ)) := by
  unfold Kconst
  have : 0 < 1 - q := by linarith
  have : 0 < β - γ := by linarith
  field_simp

theorem postA_le_iff (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) {s : ℝ}
    (hv : 1 / 2 ≤ v s ∧ v s ≤ 1) :
    postA v q s ≤ (β - γ) / β ↔ v s ≤ 1 / (Kconst β γ q + 1) := by
  rw [inv_K1_eq hγ hβ hq0 hq1]
  unfold postA
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < β - γ := by linarith
  have hd : 0 < q * v s + (1 - q) * (1 - v s) := by
    have : 0 < q * v s := mul_pos hq0 (by linarith)
    have : 0 ≤ (1 - q) * (1 - v s) := mul_nonneg h1.le (by linarith)
    linarith
  have hd2 : 0 < q * γ + (1 - q) * (β - γ) := by positivity
  rw [div_le_div_iff₀ hd (by linarith), le_div_iff₀ hd2]
  constructor <;> intro h <;> nlinarith

theorem post0_le_iff (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) {s : ℝ}
    (hv : 1 / 2 ≤ v s ∧ v s ≤ 1) :
    post0 v q s ≤ (β - γ) / β ↔ Kconst β γ q / (Kconst β γ q + 1) ≤ v s := by
  rw [K_K1_eq hγ hβ hq0 hq1]
  unfold post0
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < β - γ := by linarith
  have hd : 0 < q * (1 - v s) + (1 - q) * v s := by
    have : 0 < (1 - q) * v s := mul_pos h1 (by linarith)
    have : 0 ≤ q * (1 - v s) := mul_nonneg hq0.le (by linarith)
    linarith
  have hd2 : 0 < q * γ + (1 - q) * (β - γ) := by positivity
  rw [div_le_div_iff₀ hd (by linarith), div_le_iff₀ hd2]
  constructor <;> intro h <;> nlinarith

theorem postA_mem (hq0 : 0 < q) (hq1 : q < 1) {s : ℝ} (hv : 1 / 2 ≤ v s ∧ v s ≤ 1) :
    0 ≤ postA v q s ∧ postA v q s ≤ 1 := by
  unfold postA
  have h1 : 0 < 1 - q := by linarith
  have hd : 0 < q * v s + (1 - q) * (1 - v s) := by
    have : 0 < q * v s := mul_pos hq0 (by linarith)
    have : 0 ≤ (1 - q) * (1 - v s) := mul_nonneg h1.le (by linarith)
    linarith
  constructor
  · exact div_nonneg (mul_nonneg hq0.le (by linarith)) hd.le
  · rw [div_le_one hd]; nlinarith

theorem post0_mem (hq0 : 0 < q) (hq1 : q < 1) {s : ℝ} (hv : 1 / 2 ≤ v s ∧ v s ≤ 1) :
    0 ≤ post0 v q s ∧ post0 v q s ≤ 1 := by
  unfold post0
  have h1 : 0 < 1 - q := by linarith
  have hd : 0 < q * (1 - v s) + (1 - q) * v s := by
    have : 0 < (1 - q) * v s := mul_pos h1 (by linarith)
    have : 0 ≤ q * (1 - v s) := mul_nonneg hq0.le (by linarith)
    linarith
  constructor
  · exact div_nonneg (mul_nonneg hq0.le (by linarith)) hd.le
  · rw [div_le_one hd]; nlinarith

/-- The closed form of the expected effort of a Bayesian signal follower, `p(x) = min(1, βx)`. -/
theorem effortV_formula (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) {s abar : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ abar) (hv : 1 / 2 ≤ v s ∧ v s ≤ 1) :
    effortV (fun x => min 1 (β * x)) γ v s abar q =
      (1 - litW v q s) * (if v s ≤ 1 / (Kconst β γ q + 1) then litA β s else litB β abar s) +
        litW v q s * (if Kconst β γ q / (Kconst β γ q + 1) ≤ v s then litA β s else litB β abar s) := by
  unfold effortV
  have hA := postA_mem hq0 hq1 hv
  have h0 := post0_mem hq0 hq1 hv
  rw [lit_effort hγ hβ hs ha hA.1 hA.2, lit_effort hγ hβ hs ha h0.1 h0.2]
  have e1 : sigA v q s = 1 - litW v q s := by unfold sigA litW; ring
  have e2 : sig0 v q s = litW v q s := by unfold sig0 litW; ring
  rw [e1, e2]
  congr 2
  · by_cases h : v s ≤ 1 / (Kconst β γ q + 1)
    · rw [if_pos ((postA_le_iff hγ hβ hq0 hq1 hv).2 h), if_pos h]; rfl
    · rw [if_neg (fun h' => h ((postA_le_iff hγ hβ hq0 hq1 hv).1 h')), if_neg h]
      unfold litB; ring_nf
  · by_cases h : Kconst β γ q / (Kconst β γ q + 1) ≤ v s
    · rw [if_pos ((post0_le_iff hγ hβ hq0 hq1 hv).2 h), if_pos h]; rfl
    · rw [if_neg (fun h' => h ((post0_le_iff hγ hβ hq0 hq1 hv).1 h')), if_neg h]
      unfold litB; ring_nf

theorem omega_neg_iff (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) :
    omega β γ q < 0 ↔ 1 < Kconst β γ q := by
  unfold omega Kconst
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < β - γ := by linarith
  rw [div_mul_div_comm, one_lt_div (by positivity)]
  constructor <;> intro h <;> nlinarith

end

/-- A positive derivative at `x` gives two points `x < s₁ < s₂ < u` with `f s₁ < f s₂`. -/
theorem two_points_of_deriv_pos {f : ℝ → ℝ} {x f' u : ℝ} (hd : HasDerivAt f f' x) (hf' : 0 < f')
    (hxu : x < u) : ∃ s1 s2, x < s1 ∧ s1 < s2 ∧ s2 < u ∧ f s1 < f s2 := by
  have h := hd.hasDerivWithinAt (s := Ioi x)
  rw [hasDerivWithinAt_iff_tendsto_slope] at h
  have hs : Ioi x \ {x} = Ioi x := by
    ext y; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, ne_of_gt h⟩⟩
  rw [hs] at h
  have hev1 : ∀ᶠ y in 𝓝[>] x, 0 < slope f x y := h.eventually (lt_mem_nhds hf')
  have hev2 : ∀ᶠ y in 𝓝[>] x, y < u := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hxu)
  obtain ⟨y0, ⟨hy0s, hy0u⟩, hy0x⟩ := ((hev1.and hev2).and self_mem_nhdsWithin).exists
  have hy0x' : x < y0 := hy0x
  have hfy0 : f x < f y0 := by
    rw [slope_def_field] at hy0s
    have := (div_pos_iff.1 hy0s)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  have hcont : Tendsto f (𝓝[>] x) (𝓝 (f x)) := hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev3 : ∀ᶠ y in 𝓝[>] x, f y < f y0 := hcont.eventually (gt_mem_nhds hfy0)
  have hev4 : ∀ᶠ y in 𝓝[>] x, y < y0 := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hy0x')
  obtain ⟨y1, ⟨hy1f, hy1y0⟩, hy1x⟩ := ((hev3.and hev4).and self_mem_nhdsWithin).exists
  exact ⟨y1, y0, hy1x, hy1y0, hy0u, hy1f⟩

theorem antitoneOn_glue_Ioc_Ici {f : ℝ → ℝ} {a b : ℝ} (h1 : AntitoneOn f (Ioc a b))
    (h2 : AntitoneOn f (Ici b)) : AntitoneOn f (Ioi a) := by
  intro x hx y hy hxy
  rcases le_or_gt b a with hba | hab
  · exact h2 (mem_Ici.2 (by have : a < x := hx; linarith)) (mem_Ici.2 (by have : a < y := hy; linarith)) hxy
  rcases le_or_gt y b with hyb | hyb
  · exact h1 ⟨hx, le_trans hxy hyb⟩ ⟨hy, hyb⟩ hxy
  rcases le_or_gt b x with hbx | hbx
  · exact h2 (mem_Ici.2 hbx) (mem_Ici.2 hyb.le) hxy
  · have e1 := h2 (mem_Ici.2 (le_refl b)) (mem_Ici.2 hyb.le) hyb.le
    have e2 := h1 ⟨hx, hbx.le⟩ ⟨hab, le_refl b⟩ hbx.le
    linarith

theorem antitoneOn_glue_Icc_Ici {f : ℝ → ℝ} {a b : ℝ} (h1 : AntitoneOn f (Icc a b))
    (h2 : AntitoneOn f (Ici b)) : AntitoneOn f (Ici a) := by
  intro x hx y hy hxy
  have hx' : a ≤ x := hx
  have hy' : a ≤ y := hy
  rcases le_or_gt y b with hyb | hyb
  · exact h1 ⟨hx', le_trans hxy hyb⟩ ⟨hy', hyb⟩ hxy
  rcases le_or_gt b x with hbx | hbx
  · exact h2 (mem_Ici.2 hbx) (mem_Ici.2 hyb.le) hxy
  · have e1 := h2 (mem_Ici.2 (le_refl b)) (mem_Ici.2 hyb.le) hyb.le
    have e2 := h1 ⟨hx', hbx.le⟩ ⟨le_trans hx' hbx.le, le_refl b⟩ hbx.le
    linarith

/-- Antitone on `[a, b]` from a derivative bound on `[a, b]`. -/
theorem antitoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hle : ∀ x, a ≤ x → x ≤ b → f' x ≤ 0) :
    AntitoneOn f (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
  · exact (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).continuousOn
  · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv]; exact hle x hx.1.le hx.2.le

section accuracy

variable {v : ℝ → ℝ}

theorem acc_deriv_nonneg (hv : IsAccuracy v) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ deriv v x := by
  have h1 := hv.concave.slope_le_deriv (mem_Ici.2 hx) (mem_Ici.2 (by linarith : 0 ≤ x + 1))
    (by linarith : x < x + 1) (hv.diff x)
  have h2 : 0 ≤ slope v x (x + 1) := by
    rw [slope_def_field]
    apply div_nonneg _ (by linarith)
    have := hv.mono.monotoneOn (mem_Ici.2 hx) (mem_Ici.2 (by linarith : 0 ≤ x + 1)) (by linarith)
    linarith
  linarith

theorem acc_deriv_anti (hv : IsAccuracy v) : AntitoneOn (deriv v) (Ici 0) :=
  hv.concave.antitoneOn_deriv (fun x _ => hv.diff x)

theorem litW_mem {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℝ} (hvs : 1 / 2 ≤ v s ∧ v s ≤ 1) :
    0 < litW v q s ∧ litW v q s < 1 := by
  unfold litW
  constructor <;> nlinarith

/-- With no critical skill, `v` stays below the critical level. -/
theorem crit_none (hv : IsAccuracy v) {c : ℝ} (hno : ¬ ∃ st, IsLeast {s : ℝ | 0 ≤ s ∧ c ≤ v s} st)
    {s : ℝ} (hs : 0 ≤ s) : v s < c := by
  by_contra h
  push Not at h
  apply hno
  set S := {s : ℝ | 0 ≤ s ∧ c ≤ v s}
  have hne : S.Nonempty := ⟨s, hs, h⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  have hcl : IsClosed S := by
    have : S = Ici 0 ∩ v ⁻¹' (Ici c) := by ext x; simp [S]
    rw [this]; exact isClosed_Ici.inter (isClosed_Ici.preimage hv.diff.continuous)
  exact ⟨sInf S, hcl.csInf_mem hne hbdd, fun x hx => csInf_le hbdd hx⟩

theorem crit_le_iff (hv : IsAccuracy v) {c st : ℝ} (hst : IsLeast {s : ℝ | 0 ≤ s ∧ c ≤ v s} st)
    {s : ℝ} (hs : 0 ≤ s) : c ≤ v s ↔ st ≤ s := by
  constructor
  · intro h; exact hst.2 ⟨hs, h⟩
  · intro h
    exact le_trans hst.1.2 (hv.mono.monotoneOn (mem_Ici.2 hst.1.1) (mem_Ici.2 hs) h)

theorem crit_ge_iff (hv : IsAccuracy v) {c st : ℝ} (hst : IsLeast {s : ℝ | 0 ≤ s ∧ c ≤ v s} st)
    (hc : v 0 ≤ c) {s : ℝ} (hs : 0 ≤ s) : v s ≤ c ↔ s ≤ st := by
  have hst0 : 0 ≤ st := hst.1.1
  constructor
  · intro h
    by_contra hlt; push Not at hlt
    have := hv.mono (mem_Ici.2 hst0) (mem_Ici.2 hs) hlt
    linarith [hst.1.2]
  · intro h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq]
      by_contra hgt; push Not at hgt
      rcases eq_or_lt_of_le hst0 with h0 | h0
      · rw [← h0] at hgt; linarith
      · -- continuity gives a smaller point in the set
        have hev : ∀ᶠ y in 𝓝 st, c < v y := hv.diff.continuous.continuousAt.eventually (lt_mem_nhds hgt)
        have hev' : ∀ᶠ y in 𝓝[<] st, c < v y ∧ 0 < y :=
          (eventually_nhdsWithin_of_eventually_nhds hev).and
            (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds h0))
        obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := (hev'.and self_mem_nhdsWithin).exists
        have := hst.2 ⟨hy2.le, hy1.le⟩
        have hy3' : y < st := hy3
        linarith
    · by_contra hgt; push Not at hgt
      have := hst.2 ⟨hs, hgt.le⟩
      linarith

end accuracy

section shapes

variable {β : ℝ}

theorem litA_anti (β : ℝ) : Antitone (litA β) := by
  intro x y hxy; unfold litA; exact max_le_max (by linarith) (le_refl 0)

theorem litB_anti (β abar : ℝ) : Antitone (litB β abar) := by
  intro x y hxy; unfold litB; exact max_le_max (by linarith) (le_refl 0)

theorem litB_le_litA {abar : ℝ} (ha : 0 ≤ abar) (s : ℝ) : litB β abar s ≤ litA β s := by
  unfold litA litB; exact max_le_max (by linarith) (le_refl 0)

theorem litG_anti {abar : ℝ} (ha : 0 ≤ abar) : Antitone (fun s => litA β s - litB β abar s) := by
  intro x y hxy
  unfold litA litB
  simp only
  rcases le_total (1 / β - x - abar) 0 with h1 | h1 <;>
  rcases le_total (1 / β - y - abar) 0 with h2 | h2 <;>
  rcases le_total (1 / β - x) 0 with h3 | h3 <;>
  rcases le_total (1 / β - y) 0 with h4 | h4 <;>
  simp only [max_eq_left, max_eq_right, *] <;> linarith

theorem litLo_le_litA {v : ℝ → ℝ} {q abar s : ℝ} (ha : 0 ≤ abar) (hw : 0 ≤ litW v q s ∧ litW v q s ≤ 1) :
    litLo β v q abar s ≤ litA β s := by
  unfold litLo
  have := litB_le_litA (β := β) ha s
  nlinarith

theorem litLo_nonneg {v : ℝ → ℝ} {q abar s : ℝ} (ha : 0 ≤ abar) (hw : 0 ≤ litW v q s) :
    0 ≤ litLo β v q abar s := by
  unfold litLo
  have := litB_le_litA (β := β) ha s
  have : 0 ≤ litB β abar s := le_max_right _ _
  nlinarith

theorem litA_eq_zero {s : ℝ} (hs : 1 / β ≤ s) : litA β s = 0 := by
  unfold litA; exact max_eq_right (by linarith)

theorem litB_eq_zero {abar s : ℝ} (ha : 0 ≤ abar) (hs : 1 / β ≤ s) : litB β abar s = 0 := by
  unfold litB; exact max_eq_right (by linarith)

theorem litLo_eq_zero {v : ℝ → ℝ} {q abar s : ℝ} (ha : 0 ≤ abar) (hs : 1 / β ≤ s) :
    litLo β v q abar s = 0 := by
  unfold litLo; rw [litA_eq_zero hs, litB_eq_zero ha hs]; ring

theorem litLo_F1 {v : ℝ → ℝ} {q abar s : ℝ} (ha : 0 ≤ abar) (hs : s ≤ 1 / β - abar) :
    litLo β v q abar s = 1 / β - s - abar + abar * litW v q s := by
  unfold litLo litA litB
  rw [show max (1 / β - s - abar) 0 = 1 / β - s - abar from max_eq_left (by linarith),
    show max (1 / β - s) 0 = 1 / β - s from max_eq_left (by linarith)]; ring

theorem litLo_F2 {v : ℝ → ℝ} {q abar s : ℝ} (hs1 : 1 / β - abar ≤ s) (hs2 : s ≤ 1 / β) :
    litLo β v q abar s = litW v q s * (1 / β - s) := by
  unfold litLo litA litB
  rw [show max (1 / β - s - abar) 0 = 0 from max_eq_right (by linarith),
    show max (1 / β - s) 0 = 1 / β - s from max_eq_left (by linarith)]; ring

end shapes

section critical

variable {β q : ℝ} {v : ℝ → ℝ}

theorem litW_hasDerivAt (hv : IsAccuracy v) (q x : ℝ) :
    HasDerivAt (litW v q) ((1 - 2 * q) * deriv v x) x := by
  unfold litW
  exact ((hv.diff x).hasDerivAt.const_mul (1 - 2 * q)).add_const q

theorem F1_hasDerivAt (hv : IsAccuracy v) (β q abar x : ℝ) :
    HasDerivAt (fun s => 1 / β - s - abar + abar * litW v q s)
      (-1 + abar * ((1 - 2 * q) * deriv v x)) x := by
  have h := ((((hasDerivAt_const x (1 / β)).fun_sub (hasDerivAt_id' x)).sub_const abar).fun_add
    ((litW_hasDerivAt hv q x).const_mul abar))
  exact h.congr_deriv (by ring)

theorem F2_hasDerivAt (hv : IsAccuracy v) (β q x : ℝ) :
    HasDerivAt (fun s => litW v q s * (1 / β - s))
      ((1 - 2 * q) * deriv v x * (1 / β - x) - litW v q x) x := by
  have h := (litW_hasDerivAt hv q x).fun_mul ((hasDerivAt_const x (1 / β)).fun_sub (hasDerivAt_id' x))
  exact h.congr_deriv (by ring)

theorem litW_mono (hv : IsAccuracy v) (hq : q < 1 / 2) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    litW v q x ≤ litW v q y := by
  unfold litW
  have := hv.mono.monotoneOn (mem_Ici.2 hx) (mem_Ici.2 (le_trans hx hxy)) hxy
  nlinarith

variable (hβ : 0 < β) (hv : IsAccuracy v) (hq0 : 0 < q) (hq : q < 1 / 2) {st abar : ℝ}
  (hst0 : 0 ≤ st) (hstT : st < 1 / β) (ha : 0 ≤ abar)
include hβ hv hq0 hq hst0 hstT ha

theorem lo_anti_small (hsm : abar < 1 / β - st)
    (hX1 : -1 + abar * ((1 - 2 * q) * deriv v st) ≤ 0)
    (hX2 : abar * ((1 - 2 * q) * deriv v (1 / β - abar)) - litW v q (1 / β - abar) ≤ 0) :
    AntitoneOn (litLo β v q abar) (Ioi st) := by
  have hc : 0 < 1 - 2 * q := by linarith
  have hTa : 0 ≤ 1 / β - abar := by linarith
  apply antitoneOn_glue_Ioc_Ici (b := 1 / β - abar)
  · have hF := antitoneOn_Icc_of_hasDerivAt (a := st) (b := 1 / β - abar)
      (fun x => F1_hasDerivAt hv β q abar x) (fun x hx1 hx2 => by
        have h1 := acc_deriv_anti hv (mem_Ici.2 hst0) (mem_Ici.2 (le_trans hst0 hx1)) hx1
        have : abar * ((1 - 2 * q) * deriv v x) ≤ abar * ((1 - 2 * q) * deriv v st) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hc.le) ha
        linarith)
    intro x hx y hy hxy
    rw [litLo_F1 ha hx.2, litLo_F1 ha hy.2]
    exact hF ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
  · apply antitoneOn_glue_Icc_Ici (b := 1 / β)
    · have hF := antitoneOn_Icc_of_hasDerivAt (a := 1 / β - abar) (b := 1 / β)
        (fun x => F2_hasDerivAt hv β q x) (fun x hx1 hx2 => by
          have hx0 : 0 ≤ x := le_trans hTa hx1
          have h1 := acc_deriv_anti hv (mem_Ici.2 hTa) (mem_Ici.2 hx0) hx1
          have h2 := acc_deriv_nonneg hv hx0
          have h3 := litW_mono hv hq hTa hx1
          have h4 : (1 - 2 * q) * deriv v x * (1 / β - x) ≤
              (1 - 2 * q) * deriv v (1 / β - abar) * (1 / β - x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc.le) (by linarith)
          have h5 : (1 - 2 * q) * deriv v (1 / β - abar) * (1 / β - x) ≤
              (1 - 2 * q) * deriv v (1 / β - abar) * abar :=
            mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg hc.le (acc_deriv_nonneg hv hTa))
          nlinarith)
      intro x hx y hy hxy
      rw [litLo_F2 hx.1 hx.2, litLo_F2 hy.1 hy.2]
      exact hF hx hy hxy
    · intro x hx y hy hxy
      rw [litLo_eq_zero ha hx, litLo_eq_zero ha hy]

theorem lo_not_anti_X1 (hsm : abar < 1 / β - st)
    (hX1 : 0 < -1 + abar * ((1 - 2 * q) * deriv v st)) :
    ¬ AntitoneOn (litLo β v q abar) (Ioi st) := by
  obtain ⟨s1, s2, h1, h12, h2, hf⟩ :=
    two_points_of_deriv_pos (F1_hasDerivAt hv β q abar st) hX1 (by linarith : st < 1 / β - abar)
  intro hanti
  have := hanti (mem_Ioi.2 h1) (mem_Ioi.2 (by linarith)) h12.le
  rw [litLo_F1 ha (by linarith), litLo_F1 ha (by linarith)] at this
  linarith

theorem lo_not_anti_X2 (hsm : abar < 1 / β - st)
    (hX2 : 0 < abar * ((1 - 2 * q) * deriv v (1 / β - abar)) - litW v q (1 / β - abar)) :
    ¬ AntitoneOn (litLo β v q abar) (Ioi st) := by
  have hTa : 0 ≤ 1 / β - abar := by linarith
  have hapos : 0 < abar := by
    rcases eq_or_lt_of_le ha with h | h
    · exfalso
      subst h
      have := (litW_mem (v := v) hq0 (by linarith) (hv.range _ hTa)).1
      simp only [zero_mul, zero_sub] at hX2; linarith
    · exact h
  have hd := F2_hasDerivAt hv β q (1 / β - abar)
  have hval : (1 - 2 * q) * deriv v (1 / β - abar) * (1 / β - (1 / β - abar)) -
      litW v q (1 / β - abar) = abar * ((1 - 2 * q) * deriv v (1 / β - abar)) -
      litW v q (1 / β - abar) := by ring
  rw [hval] at hd
  obtain ⟨s1, s2, h1, h12, h2, hf⟩ := two_points_of_deriv_pos hd hX2 (by linarith : 1 / β - abar < 1 / β)
  intro hanti
  have := hanti (mem_Ioi.2 (by linarith : st < s1)) (mem_Ioi.2 (by linarith : st < s2)) h12.le
  rw [litLo_F2 h1.le (by linarith), litLo_F2 (by linarith) h2.le] at this
  linarith

theorem lo_anti_large (hlg : 1 / β - st ≤ abar)
    (hC : (1 / β - st) * ((1 - 2 * q) * deriv v st) - litW v q st ≤ 0) :
    AntitoneOn (litLo β v q abar) (Ioi st) := by
  have hc : 0 < 1 - 2 * q := by linarith
  have h : AntitoneOn (litLo β v q abar) (Ici st) := by
    apply antitoneOn_glue_Icc_Ici (b := 1 / β)
    · have hF := antitoneOn_Icc_of_hasDerivAt (a := st) (b := 1 / β)
        (fun x => F2_hasDerivAt hv β q x) (fun x hx1 hx2 => by
          have hx0 : 0 ≤ x := le_trans hst0 hx1
          have h1 := acc_deriv_anti hv (mem_Ici.2 hst0) (mem_Ici.2 hx0) hx1
          have h3 := litW_mono hv hq hst0 hx1
          have h4 : (1 - 2 * q) * deriv v x * (1 / β - x) ≤
              (1 - 2 * q) * deriv v st * (1 / β - x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc.le) (by linarith)
          have h5 : (1 - 2 * q) * deriv v st * (1 / β - x) ≤ (1 - 2 * q) * deriv v st * (1 / β - st) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc.le (acc_deriv_nonneg hv hst0))
          nlinarith)
      intro x hx y hy hxy
      rw [litLo_F2 (by linarith [hx.1]) hx.2, litLo_F2 (by linarith [hy.1]) hy.2]
      exact hF hx hy hxy
    · intro x hx y hy hxy
      rw [litLo_eq_zero ha hx, litLo_eq_zero ha hy]
  exact h.mono Ioi_subset_Ici_self

theorem lo_not_anti_C (hlg : 1 / β - st ≤ abar)
    (hC : 0 < (1 / β - st) * ((1 - 2 * q) * deriv v st) - litW v q st) :
    ¬ AntitoneOn (litLo β v q abar) (Ioi st) := by
  have hd := F2_hasDerivAt hv β q st
  have hval : (1 - 2 * q) * deriv v st * (1 / β - st) - litW v q st =
      (1 / β - st) * ((1 - 2 * q) * deriv v st) - litW v q st := by ring
  rw [hval] at hd
  obtain ⟨s1, s2, h1, h12, h2, hf⟩ := two_points_of_deriv_pos hd hC hstT
  intro hanti
  have := hanti (mem_Ioi.2 h1) (mem_Ioi.2 (by linarith)) h12.le
  rw [litLo_F2 (s := s1) (by linarith) (by linarith), litLo_F2 (s := s2) (by linarith) h2.le] at this
  linarith

end critical

section assembly

variable {β γ q : ℝ} {v : ℝ → ℝ}

theorem shape_neg (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAccuracy v)
    (hω : omega β γ q < 0) {s abar : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ abar) :
    effortV (fun x => min 1 (β * x)) γ v s abar q =
      if critLevel β γ q ≤ v s then litLo β v q abar s else litB β abar s := by
  have hvs := hv.range s hs
  have hK := (omega_neg_iff hγ hβ hq0 hq1).1 hω
  rw [effortV_formula hγ hβ hq0 hq1 hs ha hvs]
  have hc : critLevel β γ q = Kconst β γ q / (Kconst β γ q + 1) := by
    unfold critLevel; rw [if_pos hω]
  have hn : ¬ v s ≤ 1 / (Kconst β γ q + 1) := by
    intro h
    have : 1 / (Kconst β γ q + 1) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith [hvs.1]
  rw [if_neg hn, hc]
  split_ifs <;> (try unfold litLo) <;> ring

theorem shape_nonneg (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAccuracy v)
    (hω : 0 ≤ omega β γ q) {s abar : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ abar) :
    effortV (fun x => min 1 (β * x)) γ v s abar q =
      if v s ≤ critLevel β γ q then litA β s else litLo β v q abar s := by
  have hvs := hv.range s hs
  have hK : Kconst β γ q ≤ 1 := by
    by_contra h; push Not at h
    have := (omega_neg_iff hγ hβ hq0 hq1).2 h; linarith
  have hK0 := Kconst_pos hγ hβ hq0 hq1
  rw [effortV_formula hγ hβ hq0 hq1 hs ha hvs]
  have hc : critLevel β γ q = 1 / (Kconst β γ q + 1) := by
    unfold critLevel; rw [if_neg (not_lt.2 hω)]
  have hp : Kconst β γ q / (Kconst β γ q + 1) ≤ v s := by
    have : Kconst β γ q / (Kconst β γ q + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith [hvs.1]
  rw [if_pos hp, hc]
  split_ifs <;> (try unfold litLo) <;> ring

theorem critLevel_ge_half (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1)
    (hω : 0 ≤ omega β γ q) : 1 / 2 ≤ critLevel β γ q := by
  have hK : Kconst β γ q ≤ 1 := by
    by_contra h; push Not at h
    have := (omega_neg_iff hγ hβ hq0 hq1).2 h; linarith
  have hK0 := Kconst_pos hγ hβ hq0 hq1
  unfold critLevel; rw [if_neg (not_lt.2 hω)]
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith

theorem critLevel_gt_half (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1)
    (hω : omega β γ q < 0) : 1 / 2 < critLevel β γ q := by
  have hK := (omega_neg_iff hγ hβ hq0 hq1).1 hω
  unfold critLevel; rw [if_pos hω]
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith

theorem litLo_cont_abar (β : ℝ) (v : ℝ → ℝ) (q s : ℝ) :
    Continuous (fun abar => litLo β v q abar s) := by
  unfold litLo litB litA; fun_prop

/-- Not monotone from two points. -/
theorem not_monotoneOn_of {f : ℝ → ℝ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (h : f y < f x) :
    ¬ MonotoneOn f (Ici 0) := fun hm =>
  absurd (hm (mem_Ici.2 hx) (mem_Ici.2 (le_trans hx hxy)) hxy) (not_le.2 h)

end assembly

end HumanAIProd

namespace HumanAIProd

open Set Filter Topology

section closure

variable {β q : ℝ} {v : ℝ → ℝ}
variable (hβ : 0 < β) (hv : IsAccuracy v) (hq0 : 0 < q) (hq : q < 1 / 2) {st : ℝ}
  (hst0 : 0 ≤ st) (hstT : st < 1 / β)
include hβ hv hq0 hq hst0 hstT

/-- If the lower branch fails to be decreasing for some `ā`, the boundary quantity `C` is positive. -/
theorem psi_imp_C {a : ℝ} (ha : 0 ≤ a) (h : ¬ AntitoneOn (litLo β v q a) (Ioi st)) :
    0 < (1 / β - st) * ((1 - 2 * q) * deriv v st) - litW v q st := by
  have hc : 0 < 1 - 2 * q := by linarith
  have hvst := hv.range st hst0
  have hw := litW_mem (v := v) hq0 (by linarith) hvst
  have hd0 := acc_deriv_nonneg hv hst0
  have hcd : 0 ≤ (1 - 2 * q) * deriv v st := mul_nonneg hc.le hd0
  by_contra hC
  push Not at hC
  rcases lt_or_ge a (1 / β - st) with hsm | hlg
  · apply h
    apply lo_anti_small hβ hv hq0 hq hst0 hstT ha hsm
    · by_contra hX1
      push Not at hX1
      have : a * ((1 - 2 * q) * deriv v st) ≤ (1 / β - st) * ((1 - 2 * q) * deriv v st) :=
        mul_le_mul_of_nonneg_right hsm.le hcd
      linarith [hw.2]
    · have hTa : st ≤ 1 / β - a := by linarith
      have hTa0 : 0 ≤ 1 / β - a := by linarith
      have h1 := acc_deriv_anti hv (mem_Ici.2 hst0) (mem_Ici.2 hTa0) hTa
      have h2 := litW_mono hv hq hst0 hTa
      have hdT := acc_deriv_nonneg hv hTa0
      have h3 : a * ((1 - 2 * q) * deriv v (1 / β - a)) ≤ a * ((1 - 2 * q) * deriv v st) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hc.le) ha
      have h4 : a * ((1 - 2 * q) * deriv v st) ≤ (1 / β - st) * ((1 - 2 * q) * deriv v st) :=
        mul_le_mul_of_nonneg_right hsm.le hcd
      linarith
  · exact h (lo_anti_large hβ hv hq0 hq hst0 hstT ha hlg hC)

/-- Upward closure in `ā` of the failure of monotonicity of the lower branch. -/
theorem psi_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h : ¬ AntitoneOn (litLo β v q a) (Ioi st)) :
    ¬ AntitoneOn (litLo β v q b) (Ioi st) := by
  have hb : 0 ≤ b := le_trans ha hab
  have hc : 0 < 1 - 2 * q := by linarith
  rcases lt_or_ge b (1 / β - st) with hsm | hlg
  · have hasm : a < 1 / β - st := lt_of_le_of_lt hab hsm
    have hX : 0 < -1 + a * ((1 - 2 * q) * deriv v st) ∨
        0 < a * ((1 - 2 * q) * deriv v (1 / β - a)) - litW v q (1 / β - a) := by
      by_contra hn
      push Not at hn
      exact h (lo_anti_small hβ hv hq0 hq hst0 hstT ha hasm hn.1 hn.2)
    rcases hX with hX1 | hX2
    · apply lo_not_anti_X1 hβ hv hq0 hq hst0 hstT hb hsm
      have hcd : 0 ≤ (1 - 2 * q) * deriv v st := mul_nonneg hc.le (acc_deriv_nonneg hv hst0)
      have : a * ((1 - 2 * q) * deriv v st) ≤ b * ((1 - 2 * q) * deriv v st) :=
        mul_le_mul_of_nonneg_right hab hcd
      linarith
    · apply lo_not_anti_X2 hβ hv hq0 hq hst0 hstT hb hsm
      have hTb0 : 0 ≤ 1 / β - b := by linarith
      have hTba : 1 / β - b ≤ 1 / β - a := by linarith
      have h1 := acc_deriv_anti hv (mem_Ici.2 hTb0) (mem_Ici.2 (by linarith : 0 ≤ 1 / β - a)) hTba
      have h2 := litW_mono hv hq hTb0 hTba
      have hdb := acc_deriv_nonneg hv hTb0
      have h3 : a * ((1 - 2 * q) * deriv v (1 / β - a)) ≤ a * ((1 - 2 * q) * deriv v (1 / β - b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hc.le) ha
      have h4 : a * ((1 - 2 * q) * deriv v (1 / β - b)) ≤ b * ((1 - 2 * q) * deriv v (1 / β - b)) :=
        mul_le_mul_of_nonneg_right hab (mul_nonneg hc.le hdb)
      linarith
  · exact lo_not_anti_C hβ hv hq0 hq hst0 hstT hb hlg (psi_imp_C hβ hv hq0 hq hst0 hstT ha h)

end closure

/-- Openness: a strict violation of monotonicity persists under small decreases of the parameter. -/
theorem not_anti_open {f : ℝ → ℝ → ℝ} {U : Set ℝ} (hf : ∀ s, Continuous fun a => f a s) {a : ℝ}
    (ha : 0 < a) (h : ¬ AntitoneOn (f a) U) : ∃ b, 0 ≤ b ∧ b < a ∧ ¬ AntitoneOn (f b) U := by
  unfold AntitoneOn at h
  push Not at h
  obtain ⟨x, hx, y, hy, hxy, hlt⟩ := h
  have hg : Continuous fun t => f t y - f t x := (hf y).sub (hf x)
  have hga : 0 < f a y - f a x := by linarith
  have hev : ∀ᶠ t in 𝓝 a, 0 < f t y - f t x := (hg.tendsto a).eventually (lt_mem_nhds hga)
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨max 0 (a - ε / 2), le_max_left _ _, max_lt ha (by linarith), ?_⟩
  intro hb
  have hd : dist (max 0 (a - ε / 2)) a < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor
    · have := le_max_right 0 (a - ε / 2); linarith
    · have : max 0 (a - ε / 2) ≤ a := max_le ha.le (by linarith)
      linarith
  have h1 := H hd
  have h2 := hb hx hy hxy
  try simp only at h1
  linarith

section assembly2

variable {β γ q : ℝ} {v : ℝ → ℝ}

theorem effort_zero_abar (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAccuracy v)
    {s : ℝ} (hs : 0 ≤ s) : effortV (fun x => min 1 (β * x)) γ v s 0 q = litA β s := by
  rw [effortV_formula hγ hβ hq0 hq1 hs le_rfl (hv.range s hs)]
  have hB : litB β 0 s = litA β s := by unfold litB litA; ring_nf
  simp only [hB, ite_self]
  ring

theorem anti_of_eqOn {f g : ℝ → ℝ} (h : ∀ s, 0 ≤ s → f s = g s) (hg : Antitone g) :
    AntitoneOn f (Ici 0) := by
  intro x hx y hy hxy
  rw [h x hx, h y hy]
  exact hg hxy

theorem effort_zero_anti (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAccuracy v) :
    AntitoneOn (fun s => effortV (fun x => min 1 (β * x)) γ v s 0 q) (Ici 0) :=
  anti_of_eqOn (fun s hs => effort_zero_abar hγ hβ hq0 hq1 hv hs) (litA_anti β)

/-- Shape for `ω ≥ 0` with a finite critical skill. -/
theorem shape_nonneg_st (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAccuracy v)
    (hω : 0 ≤ omega β γ q) {st : ℝ} (hst : IsCritSkill v β γ q st) {s abar : ℝ} (hs : 0 ≤ s)
    (ha : 0 ≤ abar) :
    effortV (fun x => min 1 (β * x)) γ v s abar q =
      if s ≤ st then litA β s else litLo β v q abar s := by
  rw [shape_nonneg hγ hβ hq0 hq1 hv hω hs ha]
  have hc0 : v 0 ≤ critLevel β γ q := by
    rw [hv.zero]; exact critLevel_ge_half hγ hβ hq0 hq1 hω
  exact if_congr (crit_ge_iff hv hst hc0 hs) rfl rfl

/-- Combination: for `ω ≥ 0`, the effort is decreasing iff the lower branch is decreasing past `s̃`. -/
theorem combine_nonneg (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAccuracy v)
    (hω : 0 ≤ omega β γ q) {st : ℝ} (hst : IsCritSkill v β γ q st) {abar : ℝ} (ha : 0 ≤ abar) :
    AntitoneOn (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q) (Ici 0) ↔
      AntitoneOn (litLo β v q abar) (Ioi st) := by
  have hst0 : 0 ≤ st := hst.1.1
  have hE := fun s (hs : 0 ≤ s) => shape_nonneg_st hγ hβ hq0 hq1 hv hω hst hs ha
  constructor
  · intro h x hx y hy hxy
    have hx' : st < x := hx
    have hy' : st < y := hy
    have := h (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) hxy
    simp only at this
    rwa [hE x (by linarith), hE y (by linarith), if_neg (not_le.2 hx'), if_neg (not_le.2 hy')] at this
  · intro h x hx y hy hxy
    have hx' : 0 ≤ x := hx
    have hy' : 0 ≤ y := hy
    simp only
    rw [hE x hx', hE y hy']
    by_cases hyst : y ≤ st
    · rw [if_pos hyst, if_pos (le_trans hxy hyst)]; exact litA_anti β hxy
    · rw [if_neg hyst]
      have hw := litW_mem (v := v) hq0 hq1 (hv.range y hy')
      have h1 := litLo_le_litA (β := β) ha ⟨hw.1.le, hw.2.le⟩ (s := y)
      by_cases hxst : x ≤ st
      · rw [if_pos hxst]; exact le_trans h1 (litA_anti β hxy)
      · rw [if_neg hxst]
        exact h (mem_Ioi.2 (not_le.1 hxst)) (mem_Ioi.2 (not_le.1 hyst)) hxy

/-- For `ω ≥ 0`, the effort is never increasing: it falls from `1/β` at `s = 0` to `0` at `1/β`. -/
theorem not_mono_nonneg (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAccuracy v)
    (hω : 0 ≤ omega β γ q) {abar : ℝ} (ha : 0 ≤ abar) :
    ¬ MonotoneOn (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q) (Ici 0) := by
  have hβ0 : 0 < β := by linarith
  have hT : 0 < 1 / β := by positivity
  apply not_monotoneOn_of le_rfl hT.le
  try simp only
  rw [shape_nonneg hγ hβ hq0 hq1 hv hω hT.le ha, shape_nonneg hγ hβ hq0 hq1 hv hω le_rfl ha]
  have hc0 : v 0 ≤ critLevel β γ q := by
    rw [hv.zero]; exact critLevel_ge_half hγ hβ hq0 hq1 hω
  rw [if_pos hc0]
  have h0 : litA β 0 = 1 / β := by unfold litA; rw [max_eq_left (by linarith)]; ring
  rw [h0]
  split_ifs
  · rw [litA_eq_zero le_rfl]; exact hT
  · rw [litLo_eq_zero ha le_rfl]; exact hT

/-- For `q ≥ 1/2` the lower branch is decreasing everywhere. -/
theorem litLo_anti_qbig (hv : IsAccuracy v) (hq : 1 / 2 ≤ q) (hq1 : q < 1) {abar : ℝ} (ha : 0 ≤ abar) :
    AntitoneOn (litLo β v q abar) (Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  unfold litLo
  have hvxy := hv.mono.monotoneOn hx hy hxy
  have hwy : litW v q y ≤ litW v q x := by unfold litW; nlinarith
  have hwy0 := (litW_mem (v := v) (by linarith) hq1 (hv.range y hy')).1
  have hG := litG_anti (β := β) ha hxy
  simp only at hG
  have hG0 := litB_le_litA (β := β) ha x
  have hB := litB_anti β abar hxy
  have h1 : litW v q y * (litA β y - litB β abar y) ≤ litW v q y * (litA β x - litB β abar x) :=
    mul_le_mul_of_nonneg_left hG hwy0.le
  have h2 : litW v q y * (litA β x - litB β abar x) ≤ litW v q x * (litA β x - litB β abar x) :=
    mul_le_mul_of_nonneg_right hwy (by linarith)
  linarith

theorem litB_lip (β abar : ℝ) {x y : ℝ} (hxy : x ≤ y) : litB β abar x ≤ litB β abar y + (y - x) := by
  unfold litB
  apply max_le
  · have := le_max_left (1 / β - y - abar) 0; linarith
  · have := le_max_right (1 / β - y - abar) 0; linarith

/-- Case (a) of Condition 5.3: for every `ā > 0` the effort is non-monotonic. -/
theorem nonmono_neg (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAccuracy v)
    (hω : omega β γ q < 0) {st : ℝ} (hst : IsCritSkill v β γ q st) (hstT : st < 1 / β)
    {abar : ℝ} (ha : 0 < abar) :
    NonMonotonic (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q) := by
  have hst0 : 0 ≤ st := hst.1.1
  have hE : ∀ s, 0 ≤ s → effortV (fun x => min 1 (β * x)) γ v s abar q =
      if st ≤ s then litLo β v q abar s else litB β abar s := by
    intro s hs
    rw [shape_neg hγ hβ hq0 hq1 hv hω hs ha.le]; exact if_congr (crit_le_iff hv hst hs) rfl rfl
  have hstpos : 0 < st := by
    rcases eq_or_lt_of_le hst0 with h | h
    · exfalso
      have h1 := hst.1.2
      rw [← h, hv.zero] at h1
      have := critLevel_gt_half hγ hβ hq0 hq1 hω
      linarith
    · exact h
  have hw := litW_mem (v := v) hq0 hq1 (hv.range st hst0)
  have hAB : 0 < litA β st - litB β abar st := by
    unfold litA litB
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 / β - st)]
    have : max (1 / β - st - abar) 0 < 1 / β - st := max_lt (by linarith) (by linarith)
    linarith
  set g := litLo β v q abar st - litB β abar st with hg
  have hgpos : 0 < g := by
    rw [hg]; unfold litLo; have := mul_pos hw.1 hAB; linarith
  have hEst : effortV (fun x => min 1 (β * x)) γ v st abar q = litLo β v q abar st := by
    rw [hE st hst0, if_pos le_rfl]
  have hB0 : 0 ≤ litB β abar st := le_max_right _ _
  constructor
  · apply not_monotoneOn_of hst0 hstT.le
    try simp only
    rw [hEst, hE (1 / β) (by linarith), if_pos hstT.le, litLo_eq_zero ha.le le_rfl]
    linarith
  · intro hanti
    set s1 := st - min st g / 2 with hs1
    have hm1 : 0 < min st g := lt_min hstpos hgpos
    have hm2 : min st g ≤ st := min_le_left _ _
    have hm3 : min st g ≤ g := min_le_right _ _
    have hs10 : 0 ≤ s1 := by rw [hs1]; linarith
    have hs1st : s1 < st := by rw [hs1]; linarith
    have := hanti (mem_Ici.2 hs10) (mem_Ici.2 hst0) hs1st.le
    simp only at this
    rw [hEst, hE s1 hs10, if_neg (not_le.2 hs1st)] at this
    have hl := litB_lip β abar hs1st.le
    have : st - s1 ≤ g / 2 := by rw [hs1]; linarith
    linarith

theorem litLo_zero (β : ℝ) (v : ℝ → ℝ) (q s : ℝ) : litLo β v q 0 s = litA β s := by
  have hB : litB β 0 s = litA β s := by unfold litB litA; ring_nf
  unfold litLo; rw [hB]; ring

/-- Part 2 of Lemma 5.4: without Condition 5.3 the effort is decreasing for every `ā ≥ 0`. -/
theorem anti_of_not_cond (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAccuracy v)
    (hn : ¬ Condition53 v β γ q) {abar : ℝ} (ha : 0 ≤ abar) :
    AntitoneOn (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q) (Ici 0) := by
  have hβ0 : 0 < β := by linarith
  by_cases hω : omega β γ q < 0
  · apply anti_of_eqOn (g := litB β abar) _ (litB_anti β abar)
    intro s hs
    rw [shape_neg hγ hβ hq0 hq1 hv hω hs ha]
    split_ifs with hc
    · by_cases hex : ∃ st, IsCritSkill v β γ q st
      · obtain ⟨st, hst⟩ := hex
        have hTst : 1 / β ≤ st := by
          by_contra h; push Not at h; exact hn ⟨st, hst, Or.inl ⟨hω, h⟩⟩
        have hsst : st ≤ s := (crit_le_iff hv hst hs).1 hc
        rw [litLo_eq_zero ha (by linarith), litB_eq_zero ha (by linarith)]
      · exfalso; have := crit_none hv hex hs; linarith
    · rfl
  · push Not at hω
    by_cases hex : ∃ st, IsCritSkill v β γ q st
    · obtain ⟨st, hst⟩ := hex
      rw [combine_nonneg hγ hβ hq0 hq1 hv hω hst ha]
      by_cases hq : q < 1 / 2
      · by_cases hT : st < 1 / β
        · by_contra h
          apply hn
          refine ⟨st, hst, Or.inr ⟨hω, hq, ?_⟩⟩
          have := psi_imp_C hβ0 hv hq0 hq hst.1.1 hT ha h
          unfold litW at this; linarith
        · push Not at hT
          intro x hx y hy hxy
          have hx' : st < x := hx
          have hy' : st < y := hy
          rw [litLo_eq_zero ha (by linarith), litLo_eq_zero ha (by linarith)]
      · push Not at hq
        exact (litLo_anti_qbig hv hq hq1 ha).mono
          (fun x hx => mem_Ici.2 (le_trans hst.1.1 (le_of_lt hx)))
    · apply anti_of_eqOn (g := litA β) _ (litA_anti β)
      intro s hs
      rw [shape_nonneg hγ hβ hq0 hq1 hv hω hs ha, if_pos (crit_none hv hex hs).le]

/-- Lemma 5.4, strengthened with footnote 12 (`ã = 0` in case (a)). -/
theorem lemma54_strong (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAccuracy v) :
    (Condition53 v β γ q →
        ∃ atil : ℝ, 0 ≤ atil ∧ (omega β γ q < 0 → atil = 0) ∧
          (∀ abar, atil < abar →
            NonMonotonic (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q)) ∧
          (∀ abar, 0 ≤ abar → abar ≤ atil →
            AntitoneOn (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q) (Ici 0))) ∧
      (¬ Condition53 v β γ q → ∀ abar, 0 ≤ abar →
        AntitoneOn (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q) (Ici 0)) := by
  refine ⟨fun hc => ?_, fun hn a ha => anti_of_not_cond hγ hβ hq0 hq1 hv hn ha⟩
  have hβ0 : 0 < β := by linarith
  obtain ⟨st, hst, hcase⟩ := hc
  have hst0 : 0 ≤ st := hst.1.1
  rcases hcase with ⟨hω, hT⟩ | ⟨hω, hq, hC⟩
  · refine ⟨0, le_rfl, fun _ => rfl, fun a ha => nonmono_neg hγ hβ hq0 hq1 hv hω hst hT ha,
      fun a ha0 ha => ?_⟩
    have : a = 0 := le_antisymm ha ha0
    subst this
    exact effort_zero_anti hγ hβ hq0 hq1 hv
  · have hC' : 0 < (1 / β - st) * ((1 - 2 * q) * deriv v st) - litW v q st := by
      unfold litW; linarith
    have hT : st < 1 / β := by
      by_contra h; push Not at h
      have hw := litW_mem (v := v) hq0 hq1 (hv.range st hst0)
      have : (1 / β - st) * ((1 - 2 * q) * deriv v st) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (mul_nonneg (by linarith) (acc_deriv_nonneg hv hst0))
      linarith
    set S := {a : ℝ | 0 ≤ a ∧ ¬ AntitoneOn (litLo β v q a) (Ioi st)} with hS
    have hDS : 1 / β - st ∈ S :=
      ⟨by linarith, lo_not_anti_C hβ0 hv hq0 hq hst0 hT (by linarith) le_rfl hC'⟩
    have hbdd : BddBelow S := ⟨0, fun a ha => ha.1⟩
    have hne : S.Nonempty := ⟨_, hDS⟩
    have hpsi : ∀ a, 0 ≤ a →
        (¬ AntitoneOn (fun s => effortV (fun x => min 1 (β * x)) γ v s a q) (Ici 0) ↔
          ¬ AntitoneOn (litLo β v q a) (Ioi st)) :=
      fun a ha => not_congr (combine_nonneg hγ hβ hq0 hq1 hv hω hst ha)
    refine ⟨sInf S, le_csInf hne (fun a ha => ha.1), fun h => absurd h (not_lt.2 hω), ?_, ?_⟩
    · intro a ha
      obtain ⟨b, hbS, hba⟩ := exists_lt_of_csInf_lt hne ha
      have ha0 : 0 ≤ a := by linarith [hbS.1]
      exact ⟨not_mono_nonneg hγ hβ hq0 hq1 hv hω ha0,
        (hpsi a ha0).2 (psi_mono hβ0 hv hq0 hq hst0 hT hbS.1 hba.le hbS.2)⟩
    · intro a ha0 ha
      by_contra hna
      have hpa := (hpsi a ha0).1 hna
      have hle : sInf S ≤ a := csInf_le hbdd ⟨ha0, hpa⟩
      have hapos : 0 < a := by
        rcases eq_or_lt_of_le ha0 with h | h
        · exfalso
          subst h
          apply hpa
          intro x _ y _ hxy
          rw [litLo_zero, litLo_zero]
          exact litA_anti β hxy
        · exact h
      obtain ⟨b, hb0, hba, hb⟩ := not_anti_open (f := fun a s => litLo β v q a s)
        (fun s => litLo_cont_abar β v q s) hapos hpa
      have := csInf_le hbdd ⟨hb0, hb⟩
      linarith

end assembly2

end HumanAIProd

open HumanAIProd Set

theorem solution (β γ q : ℝ) (v lam : ℝ → ℝ) (hγ : 0 < γ) (hβ : γ < β)
    (hlam : ∀ e, 0 ≤ e → 0 < lam e) (hlam' : StrictMonoOn lam (Ici 0)) (hv : IsAccuracy v)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (Condition53 v β γ q →
        ∃ atil : ℝ, 0 ≤ atil ∧ (omega β γ q < 0 → atil = 0) ∧
          (∀ abar, atil < abar → ∃ μ : ℝ, 0 < μ ∧ ∃ (N : ℕ) (s : ℕ → ℝ), IsSkillSet N s ∧
            IsMultimodal N (piV (fun x => min 1 (β * x)) γ v lam μ abar q N s)) ∧
          (∀ abar, 0 ≤ abar → abar ≤ atil → ∀ μ : ℝ, 0 < μ → ∀ (N : ℕ) (s : ℕ → ℝ),
            IsSkillSet N s → IsUnimodal N (piV (fun x => min 1 (β * x)) γ v lam μ abar q N s))) ∧
      (¬ Condition53 v β γ q → ∀ abar, 0 ≤ abar → ∀ μ : ℝ, 0 < μ → ∀ (N : ℕ) (s : ℕ → ℝ),
        IsSkillSet N s → IsUnimodal N (piV (fun x => min 1 (β * x)) γ v lam μ abar q N s)) := by
  obtain ⟨h1, h2⟩ := lemma54_strong hγ hβ hq0 hq1 hv
  refine ⟨fun hc => ?_, fun hn abar ha => lit_unimodal _ γ v lam abar q hv.range hq0.le hq1.le
    hlam hlam' (h2 hn abar ha)⟩
  obtain ⟨atil, h0, hz, h3, h4⟩ := h1 hc
  exact ⟨atil, h0, hz,
    fun abar ha => lit_multimodal _ γ v lam abar q hv.range hq0.le hq1.le hlam hlam' (h3 abar ha).2,
    fun abar ha0 ha => lit_unimodal _ γ v lam abar q hv.range hq0.le hq1.le hlam hlam'
      (h4 abar ha0 ha)⟩
