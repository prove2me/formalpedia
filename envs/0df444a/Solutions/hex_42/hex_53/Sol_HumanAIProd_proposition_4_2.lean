-- Prove2me | solution 1 for HumanAIProd.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:17:26.939173+00:00
-- url     : https://prove2.me/submissions/71bbdacf-7e25-45c0-b695-b21035c23883

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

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

open Set Filter Real

/-- A smooth "soft minimum" production function: `x − log(1 + e^{x−L}) + log(1 + e^{−L})`,
slope `1/(1 + e^{x−L})`. -/
noncomputable def softP (L : ℝ) (x : ℝ) : ℝ :=
  x - Real.log (1 + Real.exp (x - L)) + Real.log (1 + Real.exp (-L))

noncomputable def softD (L : ℝ) (x : ℝ) : ℝ := 1 / (1 + Real.exp (x - L))

theorem softP_hasDerivAt (L x : ℝ) : HasDerivAt (softP L) (softD L x) x := by
  have h1 : HasDerivAt (fun x => 1 + Real.exp (x - L)) (Real.exp (x - L)) x := by
    have := ((hasDerivAt_id x).sub_const L).exp
    simpa using this.const_add 1
  have hpos : (0:ℝ) < 1 + Real.exp (x - L) := by positivity
  have h2 := h1.log hpos.ne'
  have h3 := ((hasDerivAt_id' x).sub h2).add_const (Real.log (1 + Real.exp (-L)))
  have he : 1 / (1 + Real.exp (x - L)) = 1 - Real.exp (x - L) / (1 + Real.exp (x - L)) := by
    field_simp; ring
  unfold softP softD
  rw [he]
  exact h3

theorem softP_deriv (L : ℝ) : deriv (softP L) = softD L :=
  funext fun x => (softP_hasDerivAt L x).deriv

theorem softD_pos (L x : ℝ) : 0 < softD L x := by unfold softD; positivity

theorem softD_lt_one (L x : ℝ) : softD L x < 1 := by
  unfold softD
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (x - L)]

theorem softD_anti (L : ℝ) : Antitone (softD L) := by
  intro x y hxy
  unfold softD
  apply one_div_le_one_div_of_le (by positivity)
  linarith [Real.exp_le_exp.2 (show x - L ≤ y - L by linarith)]

theorem softD_L (L : ℝ) : softD L L = 1 / 2 := by
  unfold softD; rw [sub_self, Real.exp_zero]; norm_num

theorem softD_differentiable (L : ℝ) : Differentiable ℝ (softD L) := by
  unfold softD
  intro x
  apply DifferentiableAt.div (differentiableAt_const _) (by fun_prop)
  positivity

theorem softP_zero (L : ℝ) : softP L 0 = 0 := by
  unfold softP; simp

theorem softP_differentiable (L : ℝ) : Differentiable ℝ (softP L) :=
  fun x => (softP_hasDerivAt L x).differentiableAt

theorem softP_strictMono (L : ℝ) : StrictMono (softP L) :=
  strictMono_of_deriv_pos (fun x => by rw [softP_deriv]; exact softD_pos L x)

theorem softP_le (L x : ℝ) : softP L x ≤ L + Real.log (1 + Real.exp (-L)) := by
  unfold softP
  have : x - L ≤ Real.log (1 + Real.exp (x - L)) := by
    have := Real.log_le_log (Real.exp_pos (x - L)) (show Real.exp (x - L) ≤ 1 + Real.exp (x - L) by linarith)
    rwa [Real.log_exp] at this
  linarith

theorem log_one_add_le {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + t) ≤ t := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
  linarith

theorem log_one_add_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.log (1 + t) :=
  Real.log_nonneg (by linarith)

theorem softP_ge (L x : ℝ) : x - Real.exp (x - L) ≤ softP L x := by
  unfold softP
  have := log_one_add_le (Real.exp_pos (x - L)).le
  have := log_one_add_nonneg (Real.exp_pos (-L)).le
  linarith

theorem softP_isProductionFn (L γ : ℝ) (hL : 0 ≤ L) (hγ : 0 < γ) : IsProductionFn (softP L) γ where
  nonneg x hx := by
    have := (softP_strictMono L).monotone hx
    rwa [softP_zero] at this
  mono := (softP_strictMono L).monotone.monotoneOn _
  concave := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (softP_differentiable L).continuous.continuousOn
      (softP_differentiable L).differentiableOn
    rw [softP_deriv]
    exact (softD_anti L).antitoneOn _
  diff := softP_differentiable L
  diff2 := by rw [softP_deriv]; exact softD_differentiable L
  growth := by
    refine ⟨γ / 2, by linarith, ?_⟩
    rw [eventually_atTop]
    refine ⟨2 * (L + 1) / γ, fun x hx => ?_⟩
    have h1 := softP_le L x
    have h2 := log_one_add_le (Real.exp_pos (-L)).le
    have h3 : Real.exp (-L) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    have h4 : 2 * (L + 1) ≤ γ * x := by
      rw [div_le_iff₀ hγ] at hx; linarith
    linarith

end HumanAIProd

open HumanAIProd Set Real

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ (p : ℝ → ℝ) (γ s q : ℝ), 0 < γ ∧ IsProductionFn p γ ∧ 0 ≤ s ∧ 0 < q ∧ q < 1 ∧
      ∃ al ah : ℝ, 0 ≤ al ∧ al < ah ∧
        0 < pstar p (fun s a => s + a) γ s al q ∧
        pstar p (fun s a => s + a) γ s ah q ≤ ε * pstar p (fun s a => s + a) γ s al q := by
  set q : ℝ := min ε 1 / 2 with hq
  have hq0 : 0 < q := by rw [hq]; have := lt_min hε one_pos; linarith
  have hqe : q ≤ ε / 2 := by rw [hq]; linarith [min_le_left ε 1]
  have hq1 : q ≤ 1 / 2 := by rw [hq]; linarith [min_le_right ε 1]
  set c : ℝ := 4 / q with hc
  have hc0 : 0 < c := by positivity
  set L : ℝ := 2 * c + 2 with hL
  have hL0 : 0 ≤ L := by positivity
  set γ : ℝ := 1 - q / 2 with hγ
  have hγ0 : 0 < γ := by linarith
  have hP := softP_isProductionFn L γ hL0 hγ0
  -- the low level `a_ℓ = 0`
  have hlow : pstar (softP L) (fun s a => s + a) γ 0 0 q = softP L (xstar (softP L) γ) := by
    unfold pstar effort xstar
    have hfun : (fun e => q * softP L (e + (0 + 0)) + (1 - q) * softP L (e + (0 + 0)) - γ * e)
        = (fun x => softP L x - γ * x) := by
      funext e; simp only [add_zero]; ring
    rw [hfun]; simp only [add_zero]; ring
  -- `x⋆ ≥ y := L − c`
  set y : ℝ := L - c with hy
  have hy0 : 0 ≤ y := by rw [hy, hL]; linarith
  have hexp : Real.exp (-c) ≤ q / 4 := by
    have h1 := Real.add_one_le_exp c
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos c)]
    have : c * (q / 4) = 1 := by rw [hc]; field_simp
    nlinarith
  have hxs : y ≤ xstar (softP L) γ := by
    apply hap_maxSet_ge hy0 _ (hap_xstar_spec hP).1
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 y)
    · exact ((softP_differentiable L).continuous.sub (continuous_const.mul continuous_id)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have hd : deriv (fun x => softP L x - γ * x) x = softD L x - γ := by
        have := ((softP_hasDerivAt L x).fun_sub ((hasDerivAt_id' x).const_mul γ))
        rw [this.deriv, mul_one]
      rw [hd]
      have hle : Real.exp (x - L) ≤ q / 4 := by
        refine le_trans (Real.exp_le_exp.2 ?_) hexp
        linarith [hx.2]
      unfold softD
      rw [sub_pos, hγ, lt_div_iff₀ (by positivity)]
      nlinarith [Real.exp_pos (x - L)]
  have hpy : y - 1 ≤ softP L y := by
    have := softP_ge L y
    have : Real.exp (y - L) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    linarith
  have hlowge : y - 1 ≤ softP L (xstar (softP L) γ) :=
    le_trans hpy ((softP_strictMono L).monotone hxs)
  -- the high level `a_h = L`: zero effort
  have heff : effort (softP L) (fun s a => s + a) γ 0 L q = 0 := by
    unfold effort
    apply hap_lm_of_strictAnti
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · exact (((continuous_const.mul ((softP_differentiable L).continuous.comp
        (continuous_id.add continuous_const))).add (continuous_const.mul
        ((softP_differentiable L).continuous.comp (continuous_id.add continuous_const)))).sub
        (continuous_const.mul continuous_id)).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun e => q * softP L (e + (0 + L)) + (1 - q) * softP L (e + (0 + 0))
          - γ * e) (q * softD L (x + (0 + L)) + (1 - q) * softD L (x + (0 + 0)) - γ) x := by
        have h1 := ((softP_hasDerivAt L (x + (0 + L))).comp x ((hasDerivAt_id' x).add_const (0 + L))).const_mul q
        have h2 := ((softP_hasDerivAt L (x + (0 + 0))).comp x ((hasDerivAt_id' x).add_const (0 + 0))).const_mul (1 - q)
        have h3 := (h1.fun_add h2).fun_sub ((hasDerivAt_id' x).const_mul γ)
        simp only [mul_one] at h3
        exact h3
      rw [hd.deriv]
      have hA : softD L (x + (0 + L)) ≤ 1 / 2 := by
        rw [← softD_L L]; apply softD_anti; simp only [zero_add]; linarith [le_of_lt (mem_Ioi.1 hx)]
      have hB := softD_lt_one L (x + (0 + 0))
      have : (1 - q) * softD L (x + (0 + 0)) < (1 - q) * 1 :=
        mul_lt_mul_of_pos_left hB (by linarith)
      nlinarith
  have hhigh : pstar (softP L) (fun s a => s + a) γ 0 L q = q * softP L L := by
    unfold pstar
    rw [heff]; simp [softP_zero]
  have hpL : softP L L ≤ L := by
    have h := softP_le L L
    unfold softP at h ⊢
    have h1 : Real.exp (-L) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have h2 : Real.log (1 + Real.exp (-L)) ≤ Real.log (1 + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [sub_self, Real.exp_zero]
    linarith
  refine ⟨softP L, γ, 0, q, hγ0, hP, le_refl 0, hq0, by linarith, 0, L, le_refl 0, ?_, ?_, ?_⟩
  · rw [hL]; positivity
  · rw [hlow]; have : 0 < y - 1 := by rw [hy, hL]; linarith
    linarith
  · rw [hhigh, hlow]
    have hy1 : y - 1 = c + 1 := by rw [hy, hL]; ring
    have h1 : q * softP L L ≤ q * L := mul_le_mul_of_nonneg_left hpL hq0.le
    have h2 : ε * (y - 1) ≤ ε * softP L (xstar (softP L) γ) :=
      mul_le_mul_of_nonneg_left hlowge hε.le
    have h3 : q * L ≤ ε * (y - 1) := by
      rw [hy1, hL]; nlinarith
    linarith
