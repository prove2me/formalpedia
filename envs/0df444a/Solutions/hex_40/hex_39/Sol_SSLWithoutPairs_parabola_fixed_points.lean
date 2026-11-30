-- Prove2me | solution 1 for SSLWithoutPairs.parabola_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:05:15.558323+00:00
-- url     : https://prove2.me/submissions/94377d18-78c5-4cfe-b109-51edec99d305

import Mathlib
import Definitions.hex_35.hex_94.Def_SSLWithoutPairs_Basic

open MeasureTheory ProbabilityTheory Filter Topology Matrix

namespace SSLWithoutPairs

theorem _root_.solution (σ η τ : ℝ) (hτ : 0 < τ) (hη : 0 < η) :
    (η ≤ τ ^ 2 / (4 * (1 + σ ^ 2)) →
      {p : ℝ | parabolaFlowP σ η τ p = 0} = {0, fixedPointMinus σ η τ, fixedPointPlus σ η τ} ∧
      0 < fixedPointMinus σ η τ ∧ fixedPointMinus σ η τ ≤ fixedPointPlus σ η τ ∧
      ∀ p : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt p (parabolaFlowP σ η τ (p t)) (Set.Ici 0) t) →
        (p 0 < fixedPointMinus σ η τ → Tendsto p atTop (𝓝 0)) ∧
        (fixedPointMinus σ η τ < p 0 → Tendsto p atTop (𝓝 (fixedPointPlus σ η τ)))) ∧
    (τ ^ 2 / (4 * (1 + σ ^ 2)) < η →
      {p : ℝ | parabolaFlowP σ η τ p = 0} = {0} ∧
      ∀ p : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt p (parabolaFlowP σ η τ (p t)) (Set.Ici 0) t) →
        Tendsto p atTop (𝓝 0)) := by
  let a := 1 + σ^2
  let D := τ^2 - 4*η*a
  have ha : 0 < a := by dsimp [a]; positivity
  have ident (x : ℝ) : 4*a*parabolaFlowP σ η τ x = x*(D-(2*a*x-τ)^2) := by
    dsimp [parabolaFlowP, D, a]; ring
  have roots (hD : 0 ≤ D) (x : ℝ) : parabolaFlowP σ η τ x = 0 ↔
      x = 0 ∨ x = fixedPointMinus σ η τ ∨ x = fixedPointPlus σ η τ := by
    have hs := Real.sq_sqrt hD
    have fac : 4*a*parabolaFlowP σ η τ x =
        -x * ((2*a*x-τ)+Real.sqrt D) * ((2*a*x-τ)-Real.sqrt D) := by
      rw [ident]; nlinarith only [congrArg (x * ·) hs]
    change _ ↔ x = 0 ∨ x = (τ - Real.sqrt D)/(2*a) ∨ x = (τ + Real.sqrt D)/(2*a)
    rw [eq_div_iff (by positivity), eq_div_iff (by positivity)]
    constructor
    · intro h
      rw [h, mul_zero, eq_comm, mul_eq_zero, mul_eq_zero, neg_eq_zero] at fac
      rcases fac with ((h|h)|h) <;> first | exact Or.inl h | right; first | left; linarith | right; linarith
    · rintro (h|h|h)
      · subst x; simp [parabolaFlowP]
      · have hz : 2*a*x-τ+Real.sqrt D = 0 := by linarith
        rw [hz, mul_zero, zero_mul] at fac
        exact (mul_eq_zero.mp fac).resolve_left (by positivity)
      · have hz : 2*a*x-τ-Real.sqrt D = 0 := by linarith
        rw [hz, mul_zero] at fac
        exact (mul_eq_zero.mp fac).resolve_left (by positivity)
  have onlyZero (hd : D < 0) (x : ℝ) : parabolaFlowP σ η τ x = 0 ↔ x = 0 := by
    constructor
    · intro h
      have hz := ident x
      rw [h, mul_zero, eq_comm, mul_eq_zero] at hz
      exact hz.resolve_right (by nlinarith [sq_nonneg (2*a*x-τ)])
    · rintro rfl; simp [parabolaFlowP]
  constructor
  · intro h
    have hd : 0 ≤ D := by
      change η ≤ τ^2 / (4*a) at h
      rw [le_div_iff₀ (by positivity)] at h
      dsimp [D]; linarith
    refine ⟨Set.ext (fun x => roots hd x), ?_, ?_, ?_⟩
    · change 0 < (τ-Real.sqrt D)/(2*a)
      apply div_pos _ (by positivity)
      have hh : Real.sqrt D < τ := (Real.sqrt_lt' hτ).mpr (by dsimp [D]; nlinarith [mul_pos hη ha])
      linarith
    · change (τ-Real.sqrt D)/(2*a) ≤ (τ+Real.sqrt D)/(2*a)
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [Real.sqrt_nonneg D]
    · intro p hp
      let f := parabolaFlowP σ η τ
      let m := fixedPointMinus σ η τ
      let M := fixedPointPlus σ η τ
      have hm : 0 < m := by
        change 0 < (τ-Real.sqrt D)/(2*a)
        apply div_pos _ (by positivity)
        have hh : Real.sqrt D < τ := (Real.sqrt_lt' hτ).mpr (by dsimp [D]; nlinarith [mul_pos hη ha])
        linarith
      have hmM : m ≤ M := by
        change (τ-Real.sqrt D)/(2*a) ≤ (τ+Real.sqrt D)/(2*a)
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [Real.sqrt_nonneg D]
      have factor (x : ℝ) : f x = -a*x*(x-m)*(x-M) := by
        have e1 : 2*a*(x-m) = 2*a*x-τ+Real.sqrt D := by
          change 2*a*(x-(τ-Real.sqrt D)/(2*a)) = _
          rw [mul_sub, mul_div_cancel₀ _ (by positivity : 2*a ≠ 0)]
          ring
        have e2 : 2*a*(x-M) = 2*a*x-τ-Real.sqrt D := by
          change 2*a*(x-(τ+Real.sqrt D)/(2*a)) = _
          rw [mul_sub, mul_div_cancel₀ _ (by positivity : 2*a ≠ 0)]
          ring
        apply mul_left_cancel₀ (show 4*a ≠ 0 by positivity)
        calc
          4*a*f x = x*(D-(2*a*x-τ)^2) := ident x
          _ = -x*((2*a*x-τ)+Real.sqrt D)*((2*a*x-τ)-Real.sqrt D) := by
            nlinarith only [congrArg (x * ·) (Real.sq_sqrt hd)]
          _ = _ := by rw [← e1, ← e2]; ring
      have cp : ContinuousOn p (Set.Ici 0) := fun t ht => (hp t ht).continuousWithinAt
      let z := fun t : ℝ => p (max 0 t)
      have cz : Continuous z := cp.comp_continuous (continuous_const.max continuous_id) (fun t => (show 0 ≤ max 0 t from le_max_left ..))
      have barriers (r : ℝ) (hr : f r = 0) (t : ℝ) (ht : 0 ≤ t) :
          (p 0 ≤ r → p t ≤ r) ∧ (r ≤ p 0 → r ≤ p t) := by
        let b := fun x : ℝ => τ*(x+r)-a*(x^2+x*r+r^2)-η
        have coef (x : ℝ) : f x = b x*(x-r) := by
          dsimp [b,a]
          change parabolaFlowP σ η τ r = 0 at hr
          dsimp [f,parabolaFlowP] at hr ⊢
          linear_combination hr
        let B := fun t : ℝ => ∫ s in (0:ℝ)..t, b (z s)
        have cb : Continuous (fun s => b (z s)) := by dsimp [b]; fun_prop
        let v := fun t => Real.exp (-B t)*(p t-r)
        have hv (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt v 0 (Set.Ici 0) s := by
          have hB : HasDerivAt B (b (z s)) s := intervalIntegral.integral_hasDerivAt_right
            (cb.intervalIntegrable _ _) cb.aestronglyMeasurable.stronglyMeasurableAtFilter cb.continuousAt
          apply (hB.neg.exp.hasDerivWithinAt.mul ((hp s hs).sub_const r)).congr_deriv
          change Real.exp (-B s) * -(b (p (max 0 s))) * (p s-r) + Real.exp (-B s)*f (p s) = 0
          rw [max_eq_right hs, coef]; ring
        have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := v) (f' := fun _ => (0:ℝ))
          (C := 0) (a := 0) (b := t) (fun x hx => (hv x hx.1).mono Set.Icc_subset_Ici_self)
          (fun x _ => by simp) t ⟨ht, le_rfl⟩
        simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at key
        have eq : Real.exp (-B t)*(p t-r) = p 0-r := by simpa [v,B] using key
        constructor <;> intro h <;> by_contra! bad
        · have := mul_pos (Real.exp_pos (-B t)) (sub_pos.mpr bad); linarith
        · have := mul_neg_of_pos_of_neg (Real.exp_pos (-B t)) (sub_neg.mpr bad); linarith
      have limroot (l : ℝ) (hlim : Tendsto p atTop (𝓝 l)) : f l = 0 := by
        have mv (t : ℝ) (ht : 0 ≤ t) : ∃ c, t ≤ c ∧ f (p c) = p (t+1)-p t := by
          obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope p (fun s => f (p s)) (show t<t+1 by linarith)
            (cp.mono fun x hx => ht.trans hx.1)
            (fun x hx => (hp x (ht.trans hx.1.le)).hasDerivAt (Ici_mem_nhds (ht.trans_lt hx.1)))
          exact ⟨c,hc.1.le,by simpa using he⟩
        choose c hc he using fun t : ℝ => mv (max 0 t) (le_max_left ..)
        have tc : Tendsto c atTop atTop := tendsto_atTop_mono (fun t => (le_max_right 0 t).trans (hc t)) tendsto_id
        have cf : Continuous f := by change Continuous (fun x : ℝ => x^2*(τ-(1+σ^2)*x)-η*x); fun_prop
        have h1 := cf.continuousAt.tendsto.comp (hlim.comp tc)
        have h2 := (hlim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hlim
        have eq : (fun t => f (p (c t))) =ᶠ[atTop] (fun t => p (t+1)-p t) := by
          filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
          simpa [max_eq_right ht] using he t
        exact tendsto_nhds_unique (h1.congr' eq) (by simpa using h2)
      have converge (r : ℝ)
          (between : ∀ t, 0 ≤ t → min (p 0) r ≤ p t ∧ p t ≤ max (p 0) r)
          (move : (∀ t, 0 ≤ t → 0 ≤ f (p t)) ∨ (∀ t, 0 ≤ t → f (p t) ≤ 0))
          (unique : ∀ l, min (p 0) r ≤ l → l ≤ max (p 0) r → f l = 0 → l = r) :
          Tendsto p atTop (𝓝 r) := by
        have ez : z =ᶠ[atTop] p := by filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht; simp [z,ht]
        have hex : ∃ l, Tendsto z atTop (𝓝 l) := by
          rcases move with inc|dec
          · have mon := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) cp
                (fun t ht => (hp t (interior_subset ht)).mono interior_subset) (fun t ht => inc t (interior_subset ht))
            exact ⟨_,tendsto_atTop_ciSup (fun t s h => mon (show 0 ≤ max 0 t from le_max_left ..) (show 0 ≤ max 0 s from le_max_left ..) (max_le_max_left 0 h) : Monotone z)
              ⟨max (p 0) r, by
                rintro x ⟨t, rfl⟩
                exact (between _ (le_max_left 0 t)).2⟩⟩
          · have mon := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) cp
                (fun t ht => (hp t (interior_subset ht)).mono interior_subset) (fun t ht => dec t (interior_subset ht))
            exact ⟨_,tendsto_atTop_ciInf (fun t s h => mon (show 0 ≤ max 0 t from le_max_left ..) (show 0 ≤ max 0 s from le_max_left ..) (max_le_max_left 0 h) : Antitone z)
              ⟨min (p 0) r, by
                rintro x ⟨t, rfl⟩
                exact (between _ (le_max_left 0 t)).1⟩⟩
        obtain ⟨l,hl⟩ := hex
        have hp' := hl.congr' ez
        have eq := unique l (le_of_tendsto_of_tendsto' tendsto_const_nhds hl (fun t => (between _ (le_max_left 0 t)).1))
          (le_of_tendsto_of_tendsto' hl tendsto_const_nhds (fun t => (between _ (le_max_left 0 t)).2)) (limroot l hp')
        rwa [eq] at hp'
      have b0 := barriers 0 ((roots hd 0).2 (Or.inl rfl))
      have bm := barriers m ((roots hd m).2 (Or.inr (Or.inl rfl)))
      have bM := barriers M ((roots hd M).2 (Or.inr (Or.inr rfl)))
      have monoOf (v : ∀ t, 0 ≤ t → 0 ≤ f (p t)) (t : ℝ) (ht : 0 ≤ t) : p 0 ≤ p t :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) cp
          (fun s hs => (hp s (interior_subset hs)).mono interior_subset) (fun s hs => v s (interior_subset hs)) (by simp) ht ht
      have antiOf (v : ∀ t, 0 ≤ t → f (p t) ≤ 0) (t : ℝ) (ht : 0 ≤ t) : p t ≤ p 0 :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) cp
          (fun s hs => (hp s (interior_subset hs)).mono interior_subset) (fun s hs => v s (interior_subset hs)) (by simp) ht ht
      constructor
      · intro hlow
        change p 0 < m at hlow
        by_cases hn : p 0 ≤ 0
        · have inc (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f (p t) := by
            rw [factor]
            have ht0 := (b0 t ht).1 hn
            exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg_of_nonpos_of_nonpos (by linarith) ht0) (by linarith)) (by linarith)
          apply converge 0 (fun t ht => by simpa [hn] using And.intro (monoOf inc t ht) ((b0 t ht).1 hn)) (Or.inl inc)
          intro l hl hu he
          rcases (roots hd l).mp he with h|h|h <;> simp [hn] at hu <;> change l = _ at h <;> first | exact h | change l = m at h; linarith | change l = M at h; linarith
        · have hn' := le_of_not_ge hn
          have dec (t : ℝ) (ht : 0 ≤ t) : f (p t) ≤ 0 := by
            rw [factor]
            have ht0 := (b0 t ht).2 hn'
            have htm := (bm t ht).1 hlow.le
            exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht0) (by linarith)) (by linarith)
          apply converge 0 (fun t ht => by simpa [hn'] using And.intro ((b0 t ht).2 hn') (antiOf dec t ht)) (Or.inr dec)
          intro l hl hu he
          rcases (roots hd l).mp he with h|h|h <;> simp [hn'] at hu <;> first | exact h | change l = m at h; linarith | change l = M at h; linarith
      · intro hhigh
        change m < p 0 at hhigh
        by_cases hn : p 0 ≤ M
        · have inc (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f (p t) := by
            rw [factor]
            have htm := (bm t ht).2 hhigh.le
            have htM := (bM t ht).1 hn
            exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
          apply converge M (fun t ht => by simpa [hn] using And.intro (monoOf inc t ht) ((bM t ht).1 hn)) (Or.inl inc)
          intro l hl hu he
          rcases (roots hd l).mp he with h|h|h <;> simp [hn] at hl <;> first | exact h | change l = m at h; linarith | linarith
        · have hn' := le_of_not_ge hn
          have dec (t : ℝ) (ht : 0 ≤ t) : f (p t) ≤ 0 := by
            rw [factor]
            have htM := (bM t ht).2 hn'
            exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
          apply converge M (fun t ht => by simpa [hn'] using And.intro ((bM t ht).2 hn') (antiOf dec t ht)) (Or.inr dec)
          intro l hl hu he
          rcases (roots hd l).mp he with h|h|h <;> simp [hn'] at hl <;> first | exact h | change l = m at h; linarith | linarith
  · intro h
    have hd : D < 0 := by
      change τ^2/(4*a) < η at h
      rw [div_lt_iff₀ (by positivity)] at h
      dsimp [D]; linarith
    refine ⟨Set.ext (fun x => onlyZero hd x), ?_⟩
    intro p hp
    let k := -D / (4*a)
    have hk : 0 < k := div_pos (neg_pos.mpr hd) (by positivity)
    have dissip (x : ℝ) : x * parabolaFlowP σ η τ x ≤ -k*x^2 := by
      have id' := congrArg (x * ·) (ident x)
      dsimp [k]
      apply le_of_mul_le_mul_left (a := 4*a) _ (by positivity)
      field_simp
      nlinarith [sq_nonneg (x*(2*a*x-τ))]
    let E := fun t => Real.exp (2*k*t) * (p t)^2
    let g := fun t => Real.exp (2*k*t) * (2*k*p t^2 + 2*p t*parabolaFlowP σ η τ (p t))
    have derivE (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt E (g t) (Set.Ici 0) t := by
      apply ((((hasDerivAt_id t).const_mul (2*k)).exp.hasDerivWithinAt).mul ((hp t ht).pow 2)).congr_deriv
      simp [g]; ring
    have haE : AntitoneOn E (Set.Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (fun t ht => (derivE t ht).continuousWithinAt)
        (fun t ht => (derivE t (interior_subset ht)).mono interior_subset) (fun t _ =>
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [dissip (p t)]))
    have bound (t : ℝ) (ht : 0 ≤ t) : |p t| ≤ Real.exp (-k*t) * |p 0| := by
      have h := haE (show (0:ℝ) ∈ Set.Ici 0 from by simp) ht ht
      simp [E] at h
      have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(2*k*t))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
      have he : Real.exp (-(2*k*t)) = Real.exp (-k*t)^2 := by
        rw [pow_two, ← Real.exp_add]; congr 1; ring
      rw [he] at hm
      simpa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos (Real.exp_pos _)] using Real.sqrt_le_sqrt hm
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop (0:ℝ)).mono bound)
    simpa [Function.comp_def, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)).mul_const |p 0|

end SSLWithoutPairs
