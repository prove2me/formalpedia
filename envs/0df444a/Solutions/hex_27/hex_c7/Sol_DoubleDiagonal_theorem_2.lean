-- Prove2me | solution 1 for DoubleDiagonal.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:46:46.444691+00:00
-- url     : https://prove2.me/submissions/e5354977-1556-428c-beec-f8f9531915d3

import Mathlib
import Definitions.hex_9d.hex_ea.Def_DoubleDiagonal_BiasCoeff
import Definitions.hex_19.hex_12.Def_DoubleDiagonal_Threshold


namespace DoubleDiagonal

open Filter Topology

/-! ## Part 1: global steady states -/

/-- closed form of the global steady state with propensity `k`. -/
noncomputable def gss (a k : ℝ) : ℝ := (-a + Real.sqrt (a ^ 2 + 4 * a * k)) / (2 * k)

lemma gss_spec (a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    0 < gss a k ∧ gss a k < 1 ∧ k * gss a k ^ 2 + a * gss a k - a = 0 := by
  have hq : 0 ≤ a ^ 2 + 4 * a * k := by positivity
  have hr := Real.sq_sqrt hq
  have hr0 := Real.sqrt_nonneg (a ^ 2 + 4 * a * k)
  unfold gss
  set r := Real.sqrt (a ^ 2 + 4 * a * k)
  have hra : a < r := by nlinarith
  refine ⟨by apply div_pos <;> nlinarith, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]
    nlinarith
  · rw [div_pow]
    field_simp
    nlinarith

lemma gss_unique (a k s : ℝ) (ha : 0 < a) (hk : 0 < k) (hs : 0 ≤ s)
    (h : k * s ^ 2 + a * s - a = 0) : s = gss a k := by
  obtain ⟨h1, _, h3⟩ := gss_spec a k ha hk
  set g := gss a k
  have : (s - g) * (k * (s + g) + a) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · nlinarith

lemma isGlobal_iff (a k s : ℝ) (ha : 0 < a) (hk : 0 < k) :
    IsGlobalSteadyState a k s ↔ s = gss a k := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hd : 0 < a + k * s := by positivity
    rw [eq_div_iff hd.ne'] at h2
    exact gss_unique a k s ha hk h0 (by nlinarith)
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := gss_spec a k ha hk
    refine ⟨h1.le, h2.le, ?_⟩
    have hd : 0 < a + k * gss a k := by positivity
    rw [eq_div_iff hd.ne']
    nlinarith

lemma globalSteadyState_eq (a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    globalSteadyState a k = gss a k := by
  have hex : ∃ s, IsGlobalSteadyState a k s := ⟨gss a k, (isGlobal_iff a k _ ha hk).2 rfl⟩
  exact (isGlobal_iff a k _ ha hk).1 (Classical.epsilon_spec hex)

lemma hatSC_eq (a : ℝ) (ha : 0 < a) : hatSC a = gss a 1 :=
  globalSteadyState_eq a 1 ha one_pos

lemma hatST_eq (a ε : ℝ) (ha : 0 < a) (hε : 0 < 1 + ε) : hatST a ε = gss a (1 + ε) :=
  globalSteadyState_eq a (1 + ε) ha hε

lemma hatSC_spec (a : ℝ) (ha : 0 < a) :
    0 < hatSC a ∧ hatSC a < 1 ∧ hatSC a ^ 2 + a * hatSC a - a = 0 := by
  rw [hatSC_eq a ha]
  have := gss_spec a 1 ha one_pos
  simpa using this

/-- `a` in terms of `φ = ŝ_C`. -/
lemma a_eq_of_hatSC (a : ℝ) (ha : 0 < a) : a = hatSC a ^ 2 / (1 - hatSC a) := by
  obtain ⟨h1, h2, h3⟩ := hatSC_spec a ha
  rw [eq_div_iff (by linarith)]
  linarith

lemma hatSC_of_phi (φ : ℝ) (h0 : 0 < φ) (h1 : φ < 1) : hatSC (φ ^ 2 / (1 - φ)) = φ := by
  have ha : 0 < φ ^ 2 / (1 - φ) := div_pos (by positivity) (by linarith)
  rw [hatSC_eq _ ha]
  symm
  apply gss_unique _ _ _ ha one_pos h0.le
  have hne : (1 - φ) ≠ 0 := by linarith
  field_simp
  ring

/-- `GTE(ε) = ŝ_C − ŝ_T(ε)`. -/
lemma gteEps_eq (a ε : ℝ) (ha : 0 < a) (hε : 0 < 1 + ε) :
    gteEps a ε = hatSC a - hatST a ε := by
  have h1 := (isGlobal_iff a 1 (hatSC a) ha one_pos).2 (hatSC_eq a ha)
  have h2 := (isGlobal_iff a (1 + ε) (hatST a ε) ha hε).2 (hatST_eq a ε ha hε)
  unfold gteEps
  rw [← h2.2.2]
  have := h1.2.2
  rw [one_mul] at this
  rw [← this]
  ring

lemma gss_hasDerivAt (a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun ε => gss a (1 + ε)) (-(gss a 1) ^ 2 / (2 * gss a 1 + a)) 0 := by
  have hq : 0 < a ^ 2 + 4 * a * (1 + 0) := by positivity
  have h1 : HasDerivAt (fun ε : ℝ => a ^ 2 + 4 * a * (1 + ε)) (4 * a) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_add 1).const_mul (4 * a)
    simpa using this.const_add (a ^ 2)
  have h2 := (h1.sqrt hq.ne').const_add (-a)
  have h3 : HasDerivAt (fun ε : ℝ => 2 * (1 + ε)) 2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_add 1).const_mul 2
  have h4 : HasDerivAt (fun ε => gss a (1 + ε)) _ 0 := h2.div h3 (by norm_num)
  refine h4.congr_deriv ?_
  have hr := Real.sq_sqrt hq.le
  have hr0 := Real.sqrt_nonneg (a ^ 2 + 4 * a * (1 + 0))
  set r := Real.sqrt (a ^ 2 + 4 * a * (1 + 0))
  have hra : a < r := by nlinarith
  have hr' : r ≠ 0 := by positivity
  unfold gss
  simp only [add_zero] at *
  have : 2 * ((-a + Real.sqrt (a ^ 2 + 4 * a * 1)) / (2 * 1)) + a = r := by simp [r]; ring
  rw [this]
  simp only [mul_one] at hr ⊢
  show _ = _
  have hr2 : r = Real.sqrt (a ^ 2 + 4 * a) := by simp [r]
  rw [← hr2]
  field_simp
  nlinarith

/-- derivative of the GTE at `0`, in terms of `φ = ŝ_C`. -/
lemma gteEps_hasDerivAt (a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun ε => gteEps a ε) (hatSC a ^ 2 / (2 * hatSC a + a)) 0 := by
  have hev : (fun ε => gteEps a ε) =ᶠ[𝓝 0] fun ε => hatSC a - gss a (1 + ε) := by
    have : ∀ᶠ ε in 𝓝 (0:ℝ), ε ∈ Set.Ioi (-1) := Ioi_mem_nhds (by norm_num)
    filter_upwards [this] with ε hε
    have hε : 0 < 1 + ε := by simp at hε; linarith
    rw [gteEps_eq a ε ha hε, hatST_eq a ε ha hε]
  have := (gss_hasDerivAt a ha).const_sub (hatSC a)
  rw [← hatSC_eq a ha] at this
  refine (this.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

end DoubleDiagonal



namespace DoubleDiagonal

open Filter Topology

/-! ## Part 2a: the experimental steady state — clean form and uniqueness -/

lemma expSS_clean (a αL ε sC sT : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < 1 + ε) (h : IsExpSteadyState a αL ε sC sT) :
    0 < sC ∧ 0 < sT ∧ 0 < denomTreated a ε sC sT ∧ 0 < denomControl a sC sT ∧
    1 - αL - sC = sC / (2 * denomTreated a ε sC sT) + sC / (2 * denomControl a sC sT) ∧
    αL - sT = (1 + ε) * sT / (2 * denomTreated a ε sC sT) + sT / (2 * denomControl a sC sT) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨hα0, hα1⟩ := hαL
  have hD1 : 0 < denomTreated a ε sC sT := by unfold denomTreated; positivity
  have hD2 : 0 < denomControl a sC sT := by unfold denomControl; positivity
  unfold F1 at h5
  unfold F2 at h6
  have e5 : 1 - αL - sC = sC / (2 * denomTreated a ε sC sT) + sC / (2 * denomControl a sC sT) := by
    field_simp at h5 ⊢; linarith
  have e6 : αL - sT = (1 + ε) * sT / (2 * denomTreated a ε sC sT) +
      sT / (2 * denomControl a sC sT) := by
    field_simp at h6 ⊢; linarith
  refine ⟨?_, ?_, hD1, hD2, e5, e6⟩
  · rcases h1.lt_or_eq with h | h
    · exact h
    · subst h; simp at e5; linarith
  · rcases h3.lt_or_eq with h | h
    · exact h
    · subst h; simp at e6; linarith

/-- key step of the uniqueness argument. -/
lemma ratio_step (a c x y x' y' A L : ℝ) (ha : 0 < a) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (hl : 1 < L) (hxl : x' ≤ L * x) (hyl : y' ≤ L * y)
    (e : A - x = x / (2 * (a + x + c * y)) + x / (2 * (a + x + y)))
    (e' : A - x' = x' / (2 * (a + x' + c * y')) + x' / (2 * (a + x' + y')))
    (hxe : x' = L * x) : False := by
  have hD1 : a + x' + c * y' < L * (a + x + c * y) := by nlinarith
  have hD2 : a + x' + y' < L * (a + x + y) := by nlinarith
  have p1 : 0 < a + x' + c * y' := by positivity
  have p2 : 0 < a + x' + y' := by positivity
  have q1 : 0 < a + x + c * y := by positivity
  have q2 : 0 < a + x + y := by positivity
  have i1 : x / (2 * (a + x + c * y)) < x' / (2 * (a + x' + c * y')) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), hxe]
    nlinarith
  have i2 : x / (2 * (a + x + y)) < x' / (2 * (a + x' + y')) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), hxe]
    nlinarith
  nlinarith

lemma ratio_step' (a c x y x' y' A L : ℝ) (ha : 0 < a) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (hl : 1 < L) (hxl : x' ≤ L * x) (hyl : y' ≤ L * y)
    (e : A - y = c * y / (2 * (a + x + c * y)) + y / (2 * (a + x + y)))
    (e' : A - y' = c * y' / (2 * (a + x' + c * y')) + y' / (2 * (a + x' + y')))
    (hye : y' = L * y) : False := by
  have hD1 : a + x' + c * y' < L * (a + x + c * y) := by nlinarith
  have hD2 : a + x' + y' < L * (a + x + y) := by nlinarith
  have p1 : 0 < a + x' + c * y' := by positivity
  have p2 : 0 < a + x' + y' := by positivity
  have q1 : 0 < a + x + c * y := by positivity
  have q2 : 0 < a + x + y := by positivity
  have i1 : c * y / (2 * (a + x + c * y)) < c * y' / (2 * (a + x' + c * y')) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), hye]
    have : 0 < c * y := by positivity
    nlinarith
  have i2 : y / (2 * (a + x + y)) < y' / (2 * (a + x' + y')) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), hye]
    nlinarith
  nlinarith

lemma expSS_le (a αL ε sC sT sC' sT' : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < 1 + ε) (h : IsExpSteadyState a αL ε sC sT)
    (h' : IsExpSteadyState a αL ε sC' sT') : sC' ≤ sC ∧ sT' ≤ sT := by
  obtain ⟨x0, y0, -, -, e1, e2⟩ := expSS_clean a αL ε sC sT ha hαL hε h
  obtain ⟨x0', y0', -, -, e1', e2'⟩ := expSS_clean a αL ε sC' sT' ha hαL hε h'
  unfold denomTreated denomControl at *
  set l := max (sC' / sC) (sT' / sT) with hl
  have hxl : sC' ≤ l * sC := by
    have : sC' / sC ≤ l := le_max_left _ _
    rwa [div_le_iff₀ x0] at this
  have hyl : sT' ≤ l * sT := by
    have : sT' / sT ≤ l := le_max_right _ _
    rwa [div_le_iff₀ y0] at this
  have hl1 : l ≤ 1 := by
    by_contra hcon
    push Not at hcon
    rcases max_choice (sC' / sC) (sT' / sT) with hm | hm
    · rw [← hl] at hm
      exact ratio_step a (1 + ε) sC sT sC' sT' (1 - αL) l ha hε x0 y0 x0' y0' hcon hxl hyl
        (by linarith [e1]) (by linarith [e1']) (by rw [hm]; field_simp)
    · rw [← hl] at hm
      exact ratio_step' a (1 + ε) sC sT sC' sT' αL l ha hε x0 y0 x0' y0' hcon hxl hyl
        (by rw [e2]) (by rw [e2']) (by rw [hm]; field_simp)
  constructor <;> nlinarith

lemma expSS_unique (a αL ε sC sT sC' sT' : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < 1 + ε) (h : IsExpSteadyState a αL ε sC sT)
    (h' : IsExpSteadyState a αL ε sC' sT') : sC' = sC ∧ sT' = sT := by
  have h1 := expSS_le a αL ε sC sT sC' sT' ha hαL hε h h'
  have h2 := expSS_le a αL ε sC' sT' sC sT ha hαL hε h' h
  exact ⟨le_antisymm h1.1 h2.1, le_antisymm h1.2 h2.2⟩

lemma expSteadyState_eq (a αL ε sC sT : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < 1 + ε) (h : IsExpSteadyState a αL ε sC sT) :
    expSC a αL ε = sC ∧ expST a αL ε = sT := by
  have hex : ∃ p : ℝ × ℝ, IsExpSteadyState a αL ε p.1 p.2 := ⟨(sC, sT), h⟩
  have hs := Classical.epsilon_spec hex
  exact expSS_unique a αL ε sC sT _ _ ha hαL hε h hs

/-! ## Part 2b: the steady state at ε = 0 -/

lemma expSS_zero (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    IsExpSteadyState a αL 0 ((1 - αL) * hatSC a) (αL * hatSC a) := by
  obtain ⟨h0, h1, h2⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  set φ := hatSC a
  have hD : 0 < a + φ := by positivity
  have hD1 : denomTreated a 0 ((1 - αL) * φ) (αL * φ) = a + φ := by
    unfold denomTreated; ring
  have hD2 : denomControl a ((1 - αL) * φ) (αL * φ) = a + φ := by
    unfold denomControl; ring
  have key : φ / (a + φ) = 1 - φ := by
    rw [div_eq_iff hD.ne']; nlinarith
  refine ⟨by positivity, by nlinarith, by positivity, by nlinarith, ?_, ?_⟩
  · unfold F1; rw [hD1, hD2]
    have : (1 - αL) * φ / (a + φ) = (1 - αL) * (1 - φ) := by rw [mul_div_assoc, key]
    rw [this]; ring
  · unfold F2; rw [hD1, hD2]
    have : αL * φ / (a + φ) = αL * (1 - φ) := by rw [mul_div_assoc, key]
    simp only [add_zero, one_mul]
    rw [this]; ring

lemma expSC_zero (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    expSC a αL 0 = (1 - αL) * hatSC a ∧ expST a αL 0 = αL * hatSC a :=
  expSteadyState_eq a αL 0 _ _ ha hαL (by norm_num) (expSS_zero a αL ha hαL)

end DoubleDiagonal



namespace DoubleDiagonal

open Filter Topology

/-! ## Part 2c: derivatives of `F₁`, `F₂` -/

lemma line_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p v : E) :
    HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p

lemma fderiv_apply_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (p v : E) (c : ℝ) (hd : DifferentiableAt ℝ g p)
    (h : HasDerivAt (fun t : ℝ => g (p + t • v)) c 0) : fderiv ℝ g p v = c := by
  have h2 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0:ℝ)) (line_hasDerivAt p v) (by simp)
  exact h2.unique h

/-- three-variable partial derivatives determine the derivative. -/
lemma hasFDerivAt_of_partials3 (g : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) (c1 c2 c3 : ℝ)
    (hd : DifferentiableAt ℝ g p)
    (h1 : HasDerivAt (fun t => g (p.1 + t, p.2.1, p.2.2)) c1 0)
    (h2 : HasDerivAt (fun t => g (p.1, p.2.1 + t, p.2.2)) c2 0)
    (h3 : HasDerivAt (fun t => g (p.1, p.2.1, p.2.2 + t)) c3 0) :
    HasFDerivAt g (c1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      c2 • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      c3 • (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := by
  have e1 : fderiv ℝ g p (1, 0, 0) = c1 :=
    fderiv_apply_of_line g p ((1:ℝ), (0:ℝ), (0:ℝ)) c1 hd (by
      have hfun : (fun t : ℝ => g (p + t • ((1:ℝ), (0:ℝ), (0:ℝ)))) = fun t => g (p.1 + t, p.2.1, p.2.2) := by
        funext t; congr 1; ext <;> simp
      rw [hfun]; exact h1)
  have e2 : fderiv ℝ g p (0, 1, 0) = c2 :=
    fderiv_apply_of_line g p ((0:ℝ), (1:ℝ), (0:ℝ)) c2 hd (by
      have hfun : (fun t : ℝ => g (p + t • ((0:ℝ), (1:ℝ), (0:ℝ)))) = fun t => g (p.1, p.2.1 + t, p.2.2) := by
        funext t; congr 1; ext <;> simp
      rw [hfun]; exact h2)
  have e3 : fderiv ℝ g p (0, 0, 1) = c3 :=
    fderiv_apply_of_line g p ((0:ℝ), (0:ℝ), (1:ℝ)) c3 hd (by
      have hfun : (fun t : ℝ => g (p + t • ((0:ℝ), (0:ℝ), (1:ℝ)))) = fun t => g (p.1, p.2.1, p.2.2 + t) := by
        funext t; congr 1; ext <;> simp
      rw [hfun]; exact h3)
  convert hd.hasFDerivAt using 1
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1:ℝ), (0:ℝ), (0:ℝ)) + v.2.1 • ((0:ℝ), (1:ℝ), (0:ℝ)) +
      v.2.2 • ((0:ℝ), (0:ℝ), (1:ℝ)) := by ext <;> simp
  conv_rhs => rw [hv]
  simp only [map_add, map_smul, e1, e2, e3]
  simp [smul_eq_mul]
  ring

/-- two-variable version. -/
lemma hasFDerivAt_of_partials2 (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (c2 c3 : ℝ)
    (hd : DifferentiableAt ℝ g p)
    (h2 : HasDerivAt (fun t => g (p.1 + t, p.2)) c2 0)
    (h3 : HasDerivAt (fun t => g (p.1, p.2 + t)) c3 0) :
    HasFDerivAt g (c2 • ContinuousLinearMap.fst ℝ ℝ ℝ + c3 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have e2 : fderiv ℝ g p (1, 0) = c2 :=
    fderiv_apply_of_line g p ((1:ℝ), (0:ℝ)) c2 hd (by
      have hfun : (fun t : ℝ => g (p + t • ((1:ℝ), (0:ℝ)))) = fun t => g (p.1 + t, p.2) := by
        funext t; congr 1; ext <;> simp
      rw [hfun]; exact h2)
  have e3 : fderiv ℝ g p (0, 1) = c3 :=
    fderiv_apply_of_line g p ((0:ℝ), (1:ℝ)) c3 hd (by
      have hfun : (fun t : ℝ => g (p + t • ((0:ℝ), (1:ℝ)))) = fun t => g (p.1, p.2 + t) := by
        funext t; congr 1; ext <;> simp
      rw [hfun]; exact h3)
  convert hd.hasFDerivAt using 1
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1:ℝ), (0:ℝ)) + v.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
  conv_rhs => rw [hv]
  simp only [map_add, map_smul, e2, e3]
  simp [smul_eq_mul]
  ring

section partials
variable (a αL e x y : ℝ)

lemma F1_d_eps (hD1 : a + x + (1 + e) * y ≠ 0) :
    HasDerivAt (fun t => F1 a αL (e + t) x y) (x * y / (2 * (a + x + (1 + e) * y) ^ 2)) 0 := by
  have hden : HasDerivAt (fun t : ℝ => a + x + (1 + (e + t)) * y) y 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_add e).const_add 1).mul_const y
    simpa using this.const_add (a + x)
  have hq := (hasDerivAt_const (0:ℝ) x).div hden (by simpa using hD1)
  have := ((hq.const_mul (1/2)).const_sub (1 - αL - x)).sub_const ((1 - 1/2) * (x / (a + x + y)))
  unfold F1 denomTreated denomControl
  refine this.congr_deriv ?_
  simp only [add_zero]
  field_simp
  ring

lemma F1_d_x (hD1 : a + x + (1 + e) * y ≠ 0) (hD2 : a + x + y ≠ 0) :
    HasDerivAt (fun t => F1 a αL e (x + t) y)
      (-1 - (a + (1 + e) * y) / (2 * (a + x + (1 + e) * y) ^ 2)
        - (a + y) / (2 * (a + x + y) ^ 2)) 0 := by
  have hx : HasDerivAt (fun t : ℝ => x + t) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add x
  have hd1 : HasDerivAt (fun t : ℝ => a + (x + t) + (1 + e) * y) 1 0 := by
    simpa [add_assoc] using (hx.const_add a).add_const ((1 + e) * y)
  have hd2 : HasDerivAt (fun t : ℝ => a + (x + t) + y) 1 0 := by
    simpa [add_assoc] using (hx.const_add a).add_const y
  have q1 := hx.div hd1 (by simpa using hD1)
  have q2 := hx.div hd2 (by simpa using hD2)
  have := ((hx.const_sub (1 - αL)).sub (q1.const_mul (1/2))).sub (q2.const_mul (1 - 1/2))
  unfold F1 denomTreated denomControl
  refine this.congr_deriv ?_
  simp only [add_zero]
  field_simp
  ring

lemma F1_d_y (hD1 : a + x + (1 + e) * y ≠ 0) (hD2 : a + x + y ≠ 0) :
    HasDerivAt (fun t => F1 a αL e x (y + t))
      (x * (1 + e) / (2 * (a + x + (1 + e) * y) ^ 2) + x / (2 * (a + x + y) ^ 2)) 0 := by
  have hy : HasDerivAt (fun t : ℝ => y + t) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add y
  have hd1 : HasDerivAt (fun t : ℝ => a + x + (1 + e) * (y + t)) (1 + e) 0 := by
    simpa using (hy.const_mul (1 + e)).const_add (a + x)
  have hd2 : HasDerivAt (fun t : ℝ => a + x + (y + t)) 1 0 := by
    simpa using hy.const_add (a + x)
  have q1 := (hasDerivAt_const (0:ℝ) x).div hd1 (by simpa using hD1)
  have q2 := (hasDerivAt_const (0:ℝ) x).div hd2 (by simpa using hD2)
  have := (((q1.const_mul (1/2)).const_sub (1 - αL - x))).sub (q2.const_mul (1 - 1/2))
  unfold F1 denomTreated denomControl
  refine this.congr_deriv ?_
  simp only [add_zero]
  field_simp
  ring

lemma F2_d_eps (hD1 : a + x + (1 + e) * y ≠ 0) :
    HasDerivAt (fun t => F2 a αL (e + t) x y)
      (-(y * (a + x)) / (2 * (a + x + (1 + e) * y) ^ 2)) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (1 + (e + t)) * y) y 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_add e).const_add 1).mul_const y
  have hden : HasDerivAt (fun t : ℝ => a + x + (1 + (e + t)) * y) y 0 := by
    simpa using hc.const_add (a + x)
  have hq := hc.div hden (by simpa using hD1)
  have := ((hq.const_mul (1/2)).const_sub (αL - y)).sub_const ((1 - 1/2) * (y / (a + x + y)))
  unfold F2 denomTreated denomControl
  refine this.congr_deriv ?_
  simp only [add_zero]
  field_simp
  ring

lemma F2_d_x (hD1 : a + x + (1 + e) * y ≠ 0) (hD2 : a + x + y ≠ 0) :
    HasDerivAt (fun t => F2 a αL e (x + t) y)
      ((1 + e) * y / (2 * (a + x + (1 + e) * y) ^ 2) + y / (2 * (a + x + y) ^ 2)) 0 := by
  have hx : HasDerivAt (fun t : ℝ => x + t) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add x
  have hd1 : HasDerivAt (fun t : ℝ => a + (x + t) + (1 + e) * y) 1 0 := by
    simpa [add_assoc] using (hx.const_add a).add_const ((1 + e) * y)
  have hd2 : HasDerivAt (fun t : ℝ => a + (x + t) + y) 1 0 := by
    simpa [add_assoc] using (hx.const_add a).add_const y
  have q1 := (hasDerivAt_const (0:ℝ) ((1 + e) * y)).div hd1 (by simpa using hD1)
  have q2 := (hasDerivAt_const (0:ℝ) y).div hd2 (by simpa using hD2)
  have := (((q1.const_mul (1/2)).const_sub (αL - y))).sub (q2.const_mul (1 - 1/2))
  unfold F2 denomTreated denomControl
  refine this.congr_deriv ?_
  simp only [add_zero]
  field_simp
  ring

lemma F2_d_y (hD1 : a + x + (1 + e) * y ≠ 0) (hD2 : a + x + y ≠ 0) :
    HasDerivAt (fun t => F2 a αL e x (y + t))
      (-1 - (1 + e) * (a + x) / (2 * (a + x + (1 + e) * y) ^ 2)
        - (a + x) / (2 * (a + x + y) ^ 2)) 0 := by
  have hy : HasDerivAt (fun t : ℝ => y + t) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add y
  have hn1 : HasDerivAt (fun t : ℝ => (1 + e) * (y + t)) (1 + e) 0 := by
    simpa using hy.const_mul (1 + e)
  have hd1 : HasDerivAt (fun t : ℝ => a + x + (1 + e) * (y + t)) (1 + e) 0 := by
    simpa using hn1.const_add (a + x)
  have hd2 : HasDerivAt (fun t : ℝ => a + x + (y + t)) 1 0 := by
    simpa using hy.const_add (a + x)
  have q1 := hn1.div hd1 (by simpa using hD1)
  have q2 := hy.div hd2 (by simpa using hD2)
  have := ((hy.const_sub αL).sub (q1.const_mul (1/2))).sub (q2.const_mul (1 - 1/2))
  unfold F2 denomTreated denomControl
  refine this.congr_deriv ?_
  simp only [add_zero]
  field_simp
  ring

end partials

end DoubleDiagonal



namespace DoubleDiagonal

open Filter Topology

/-! ## Part 2d: implicit function theorem for the experimental steady state -/

/-- the map `(ε, s_C, s_T) ↦ (F₁, F₂)`. -/
noncomputable def Fm (a αL : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (F1 a αL p.1 p.2.1 p.2.2, F2 a αL p.1 p.2.1 p.2.2)

/-- a 2×2 matrix as a continuous linear map. -/
noncomputable def mat2 (p q r s : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (r • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] lemma mat2_apply (p q r s : ℝ) (v : ℝ × ℝ) :
    mat2 p q r s v = (p * v.1 + q * v.2, r * v.1 + s * v.2) := by
  simp [mat2, smul_eq_mul]

lemma mat2_isInvertible (p q r s : ℝ) (hd : p * s - q * r ≠ 0) : (mat2 p q r s).IsInvertible := by
  set d := p * s - q * r
  refine ⟨ContinuousLinearEquiv.equivOfInverse (mat2 p q r s)
    (mat2 (s / d) (-q / d) (-r / d) (p / d)) ?_ ?_, rfl⟩
  · intro v
    simp only [mat2_apply]
    ext <;> simp only <;> field_simp <;> ring
  · intro v
    simp only [mat2_apply]
    ext <;> simp only <;> field_simp <;> ring

lemma Fm_contDiffAt (a αL : ℝ) (p : ℝ × ℝ × ℝ) (hD1 : a + p.2.1 + (1 + p.1) * p.2.2 ≠ 0)
    (hD2 : a + p.2.1 + p.2.2 ≠ 0) : ContDiffAt ℝ 1 (Fm a αL) p := by
  unfold Fm F1 F2 denomTreated denomControl
  apply ContDiffAt.prodMk
  · fun_prop (disch := assumption)
  · fun_prop (disch := assumption)

/-- the derivative of `Fm` at a point `(0, x, y)`. -/
lemma Fm_hasFDerivAt (a αL x y : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let D := a + x + y
    HasFDerivAt (Fm a αL)
      (((x * y / (2 * D ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (-1 - (a + y) / D ^ 2) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (x / D ^ 2) • (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((-(y * (a + x)) / (2 * D ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (y / D ^ 2) • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (-1 - (a + x) / D ^ 2) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      ((0 : ℝ), x, y) := by
  intro D
  have hD : 0 < D := by positivity
  have hD1 : a + x + (1 + 0) * y ≠ 0 := by simp only [add_zero, one_mul]; exact hD.ne'
  have hD2 : a + x + y ≠ 0 := hD.ne'
  have hd1 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => F1 a αL p.1 p.2.1 p.2.2) ((0:ℝ), x, y) :=
    ((Fm_contDiffAt a αL ((0:ℝ), x, y) hD1 hD2).differentiableAt one_ne_zero).fst
  have hd2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => F2 a αL p.1 p.2.1 p.2.2) ((0:ℝ), x, y) :=
    ((Fm_contDiffAt a αL ((0:ℝ), x, y) hD1 hD2).differentiableAt one_ne_zero).snd
  have h1 := hasFDerivAt_of_partials3 _ ((0:ℝ), x, y) _ _ _ hd1
    (F1_d_eps a αL 0 x y hD1) (F1_d_x a αL 0 x y hD1 hD2) (F1_d_y a αL 0 x y hD1 hD2)
  have h2 := hasFDerivAt_of_partials3 _ ((0:ℝ), x, y) _ _ _ hd2
    (F2_d_eps a αL 0 x y hD1) (F2_d_x a αL 0 x y hD1 hD2) (F2_d_y a αL 0 x y hD1 hD2)
  have h := h1.prodMk h2
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have hD' : a + x + y ≠ 0 := hD.ne'
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, D]
  ext <;> simp only [add_zero, one_mul, mul_one] <;> field_simp <;> ring


/-- Corollary 2 in Cramer form: the experimental steady state is differentiable at `0`. -/
theorem expSS_hasDerivAt (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    let x := (1 - αL) * hatSC a
    let y := αL * hatSC a
    let D := a + x + y
    let A11 := -1 - (a + y) / D ^ 2
    let A12 := x / D ^ 2
    let A21 := y / D ^ 2
    let A22 := -1 - (a + x) / D ^ 2
    let B1 := x * y / (2 * D ^ 2)
    let B2 := -(y * (a + x)) / (2 * D ^ 2)
    let detJ := A11 * A22 - A12 * A21
    HasDerivAt (fun ε => expSC a αL ε) ((-B1 * A22 + B2 * A12) / detJ) 0 ∧
    HasDerivAt (fun ε => expST a αL ε) ((-B2 * A11 + B1 * A21) / detJ) 0 ∧ 0 < detJ := by
  intro x y D A11 A12 A21 A22 B1 B2 detJ
  obtain ⟨hφ0, hφ1, hφ2⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hD : 0 < D := by positivity
  have hdet : detJ = 1 + (a + D) / D ^ 2 + a / D ^ 3 := by
    simp only [detJ, A11, A12, A21, A22]
    have hDe : D = a + x + y := rfl
    field_simp
    rw [hDe]; ring
  have hdetpos : 0 < detJ := by rw [hdet]; positivity
  set u : ℝ × ℝ × ℝ := ((0:ℝ), x, y) with hu
  have hfd := Fm_hasFDerivAt a αL x y ha hx.le hy.le
  set Lf := ((x * y / (2 * D ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (-1 - (a + y) / D ^ 2) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (x / D ^ 2) • (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((-(y * (a + x)) / (2 * D ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (y / D ^ 2) • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (-1 - (a + x) / D ^ 2) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hLf
  have hD1 : a + u.2.1 + (1 + u.1) * u.2.2 ≠ 0 := by
    simp only [hu, add_zero, one_mul]; exact hD.ne'
  have hD2 : a + u.2.1 + u.2.2 ≠ 0 := hD.ne'
  have hsd : HasStrictFDerivAt (Fm a αL) Lf u :=
    (Fm_contDiffAt a αL u hD1 hD2).hasStrictFDerivAt' hfd one_ne_zero
  have hT : Lf ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = mat2 A11 A12 A21 A22 := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [hLf, mat2, smul_eq_mul, A11, A12, A21, A22]
  have hinv : (Lf ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [hT]; exact mat2_isInvertible _ _ _ _ hdetpos.ne'
  set ψ := hsd.implicitFunctionOfProdDomain hinv with hψ
  have hψd := hsd.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  set L' := -(Lf ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).inverse ∘L
    (Lf ∘L ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) with hL'
  -- the derivative vector
  have hL1 : L' 1 = -((Lf ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).inverse
      ((Lf ∘L ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) 1)) := by rw [hL']; rfl
  have hw0 : (Lf ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (L' 1) =
      -((Lf ∘L ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) 1) := by
    rw [hL1, map_neg, hinv.self_apply_inverse]
  have hw : mat2 A11 A12 A21 A22 (L' 1) = (-B1, -B2) := by
    rw [← hT, hw0]
    simp [hLf, smul_eq_mul, B1, B2]
  have hw1 : (L' 1).1 = (-B1 * A22 + B2 * A12) / detJ ∧
      (L' 1).2 = (-B2 * A11 + B1 * A21) / detJ := by
    rw [mat2_apply] at hw
    have e1 := congrArg Prod.fst hw
    have e2 := congrArg Prod.snd hw
    simp only at e1 e2
    constructor
    · rw [eq_div_iff hdetpos.ne']; simp only [detJ]; linear_combination A22 * e1 - A12 * e2
    · rw [eq_div_iff hdetpos.ne']; simp only [detJ]; linear_combination A11 * e2 - A21 * e1
  -- eventually the implicit function is the steady state
  have hFu : Fm a αL u = (0, 0) := by
    have h0 := expSS_zero a αL ha ⟨hα0, hα1⟩
    simp only [Fm, hu]
    rw [h0.2.2.2.2.1, h0.2.2.2.2.2]
  have hev := hsd.eventually_apply_implicitFunctionOfProdDomain hinv
  have hten := hsd.tendsto_implicitFunctionOfProdDomain hinv
  have hopen : Set.Ioo 0 (1 - αL) ×ˢ Set.Ioo 0 αL ∈ 𝓝 u.2 := by
    apply prod_mem_nhds
    · apply Ioo_mem_nhds hx; simp only [x]; nlinarith
    · apply Ioo_mem_nhds hy; simp only [y]; nlinarith
  have hev2 := hten.eventually hopen
  have hev3 : ∀ᶠ ε in 𝓝 (0:ℝ), ε ∈ Set.Ioi (-1) := Ioi_mem_nhds (by norm_num)
  have heq : ∀ᶠ ε in 𝓝 (0:ℝ), expSC a αL ε = (ψ ε).1 ∧ expST a αL ε = (ψ ε).2 := by
    filter_upwards [hev, hev2, hev3] with ε h1 h2 h3
    rw [hFu] at h1
    simp only [Fm, Prod.mk.injEq] at h1
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := h2
    have h3' : -1 < ε := h3
    exact expSteadyState_eq a αL ε _ _ ha ⟨hα0, hα1⟩ (by linarith)
      ⟨a1.le, a2.le, b1.le, b2.le, h1.1, h1.2⟩
  have hder := hψd.hasFDerivAt.hasDerivAt
  refine ⟨?_, ?_, hdetpos⟩
  · have := (hasFDerivAt_fst (𝕜 := ℝ) (p := ψ 0) (E := ℝ) (F := ℝ)).comp_hasDerivAt (0:ℝ) hder
    rw [← hw1.1]
    exact this.congr_of_eventuallyEq (heq.mono fun ε h => h.1)
  · have := (hasFDerivAt_snd (𝕜 := ℝ) (p := ψ 0) (E := ℝ) (F := ℝ)).comp_hasDerivAt (0:ℝ) hder
    rw [← hw1.2]
    exact this.congr_of_eventuallyEq (heq.mono fun ε h => h.2)

end DoubleDiagonal



namespace DoubleDiagonal

open Filter Topology

/-! ## Part 3: the estimators and their derivatives -/

lemma ddEps_eq (a αL ε : ℝ) :
    ddEps a αL ε =
      ((1 / 2) * ((1 + ε) * expST a αL ε /
          (a + expSC a αL ε + (1 + ε) * expST a αL ε)) +
        (1 - 1 / 2) * (expST a αL ε / (a + expSC a αL ε + expST a αL ε))) / αL -
      ((1 / 2) * (expSC a αL ε / (a + expSC a αL ε + (1 + ε) * expST a αL ε)) +
        (1 - 1 / 2) * (expSC a αL ε / (a + expSC a αL ε + expST a αL ε))) / (1 - αL) := by
  simp [ddEps, ddEstimator, singleCohortRate, denomTreated, denomControl]

lemma tsrnEps_eq (a αL ε : ℝ) :
    tsrnEps a αL ε =
      (1 / 2) * ((1 + ε) * expST a αL ε / (a + expSC a αL ε + (1 + ε) * expST a αL ε)) /
          (1 / 2 * αL) -
      ((1 - 1 / 2) * (expST a αL ε / (a + expSC a αL ε + expST a αL ε)) +
        (1 / 2) * (expSC a αL ε / (a + expSC a αL ε + (1 + ε) * expST a αL ε)) +
        (1 - 1 / 2) * (expSC a αL ε / (a + expSC a αL ε + expST a αL ε))) / (1 - 1 / 2 * αL) := by
  simp [tsrnEps, tsrnEstimator, singleCohortRate, denomTreated, denomControl]

/-- derivatives of the experimental steady state in terms of `φ = ŝ_C`. -/
lemma expSS_hasDerivAt_phi (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ε => expSC a αL ε)
      (αL * hatSC a * (αL - 1) * (hatSC a - 1) ^ 2 / (2 * (hatSC a - 2))) 0 ∧
    HasDerivAt (fun ε => expST a αL ε)
      (-αL * hatSC a * (hatSC a - 1) * (αL * hatSC a - αL - hatSC a + 2) /
        (2 * (hatSC a - 2))) 0 := by
  obtain ⟨h1, h2, hdet⟩ := expSS_hasDerivAt a αL ha hαL
  obtain ⟨hφ0, hφ1, hφ2⟩ := hatSC_spec a ha
  have haφ := a_eq_of_hatSC a ha
  obtain ⟨hα0, hα1⟩ := hαL
  set φ := hatSC a
  clear_value φ
  subst haφ
  have h1φ : 1 - φ ≠ 0 := by linarith
  have h2φ : φ - 2 ≠ 0 := by linarith
  have hD : φ ^ 2 / (1 - φ) + (1 - αL) * φ + αL * φ ≠ 0 := by
    have : 0 < φ ^ 2 / (1 - φ) := div_pos (by positivity) (by linarith)
    nlinarith
  constructor
  · refine h1.congr_deriv ?_
    rw [div_eq_div_iff hdet.ne' (by positivity)]
    field_simp
    ring
  · refine h2.congr_deriv ?_
    rw [div_eq_div_iff hdet.ne' (by positivity)]
    field_simp
    ring


/-- the derivatives of the two estimators at `0`, in terms of `φ = ŝ_C`. -/
theorem estimators_hasDerivAt (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ε => ddEps a αL ε) (hatSC a * (1 - hatSC a) / 2) 0 ∧
    HasDerivAt (fun ε => tsrnEps a αL ε)
      ((1 - hatSC a) * (1 + hatSC a - αL) / (2 - αL)) 0 := by
  obtain ⟨hX, hY⟩ := expSS_hasDerivAt_phi a αL ha hαL
  obtain ⟨hX0, hY0⟩ := expSC_zero a αL ha hαL
  set X := fun ε => expSC a αL ε with hXdef
  set Y := fun ε => expST a αL ε with hYdef
  have hX0' : X 0 = (1 - αL) * hatSC a := hX0
  have hY0' : Y 0 = αL * hatSC a := hY0
  obtain ⟨hφ0, hφ1, hφ2⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  have hε : HasDerivAt (fun ε : ℝ => 1 + ε) 1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_add 1
  have hN := hε.mul hY
  have hD1 := (hX.const_add a).add hN
  have hD2 := (hX.const_add a).add hY
  have hD1ne : a + X 0 + (1 + 0) * Y 0 ≠ 0 := by
    rw [hX0', hY0']; positivity
  have hD2ne : a + X 0 + Y 0 ≠ 0 := by
    rw [hX0', hY0']; positivity
  have q11 := hN.div hD1 hD1ne
  have q01 := hY.div hD2 hD2ne
  have q10 := hX.div hD1 hD1ne
  have q00 := hX.div hD2 hD2ne
  have hDD := (((q11.const_mul (1/2)).add (q01.const_mul (1 - 1/2))).div_const αL).sub
    (((q10.const_mul (1/2)).add (q00.const_mul (1 - 1/2))).div_const (1 - αL))
  have hTS := ((q11.const_mul (1/2)).div_const (1/2 * αL)).sub
    ((((q01.const_mul (1 - 1/2)).add (q10.const_mul (1/2))).add
      (q00.const_mul (1 - 1/2))).div_const (1 - 1/2 * αL))
  have fDD : (fun ε => ddEps a αL ε) = fun ε =>
      ((1 / 2) * ((1 + ε) * Y ε / (a + X ε + (1 + ε) * Y ε)) +
        (1 - 1 / 2) * (Y ε / (a + X ε + Y ε))) / αL -
      ((1 / 2) * (X ε / (a + X ε + (1 + ε) * Y ε)) +
        (1 - 1 / 2) * (X ε / (a + X ε + Y ε))) / (1 - αL) := funext (ddEps_eq a αL)
  have fTS : (fun ε => tsrnEps a αL ε) = fun ε =>
      (1 / 2) * ((1 + ε) * Y ε / (a + X ε + (1 + ε) * Y ε)) / (1 / 2 * αL) -
      ((1 - 1 / 2) * (Y ε / (a + X ε + Y ε)) +
        (1 / 2) * (X ε / (a + X ε + (1 + ε) * Y ε)) +
        (1 - 1 / 2) * (X ε / (a + X ε + Y ε))) / (1 - 1 / 2 * αL) := funext (tsrnEps_eq a αL)
  have haφ := a_eq_of_hatSC a ha
  constructor
  · rw [fDD]
    refine hDD.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, hX0', hY0']
    set φ := hatSC a
    clear_value φ
    subst haφ
    have h1φ : 1 - φ ≠ 0 := by linarith
    have h2φ : φ - 2 ≠ 0 := by linarith
    have h1α : 1 - αL ≠ 0 := by linarith
    have hD : φ ^ 2 / (1 - φ) + (1 - αL) * φ + αL * φ = φ / (1 - φ) := by field_simp; ring
    have hD' : φ ^ 2 / (1 - φ) + (1 - αL) * φ + (1 + 0) * (αL * φ) = φ / (1 - φ) := by
      rw [← hD]; ring
    rw [hD, hD']
    field_simp
    ring
  · rw [fTS]
    refine hTS.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, hX0', hY0']
    set φ := hatSC a
    clear_value φ
    subst haφ
    have h1φ : 1 - φ ≠ 0 := by linarith
    have h2φ : φ - 2 ≠ 0 := by linarith
    have h2α : 2 - αL ≠ 0 := by linarith
    have h2α' : 1 - 1 / 2 * αL ≠ 0 := by linarith
    have hD : φ ^ 2 / (1 - φ) + (1 - αL) * φ + αL * φ = φ / (1 - φ) := by field_simp; ring
    have hD' : φ ^ 2 / (1 - φ) + (1 - αL) * φ + (1 + 0) * (αL * φ) = φ / (1 - φ) := by
      rw [← hD]; ring
    rw [hD, hD']
    field_simp
    ring

end DoubleDiagonal



namespace DoubleDiagonal

open Filter Topology

/-! ## Part 4: bias coefficients and Theorems 2, 3 -/

/-- `ℬ_DD` in terms of `φ = ŝ_C`. -/
noncomputable def bDDphi (φ : ℝ) : ℝ := -(φ ^ 2 * (1 - φ)) / (2 * (2 - φ))

/-- `ℬ_TSRN` in terms of `φ = ŝ_C`. -/
noncomputable def bTSphi (φ αL : ℝ) : ℝ := (1 - φ) ^ 2 * (2 + φ - 2 * αL) / ((2 - αL) * (2 - φ))

lemma gte_deriv_phi (a : ℝ) (ha : 0 < a) :
    hatSC a ^ 2 / (2 * hatSC a + a) = hatSC a * (1 - hatSC a) / (2 - hatSC a) := by
  obtain ⟨hφ0, hφ1, hφ2⟩ := hatSC_spec a ha
  have haφ := a_eq_of_hatSC a ha
  set φ := hatSC a
  clear_value φ
  subst haφ
  have h1φ : 1 - φ ≠ 0 := by linarith
  have h2φ : 2 - φ ≠ 0 := by linarith
  have : 2 * φ + φ ^ 2 / (1 - φ) = φ * (2 - φ) / (1 - φ) := by field_simp; ring
  rw [this]
  field_simp

lemma biasDD_hasDerivAt (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ε => biasDD a αL ε) (bDDphi (hatSC a)) 0 := by
  have h := (estimators_hasDerivAt a αL ha hαL).1.sub (gteEps_hasDerivAt a ha)
  refine h.congr_deriv ?_
  rw [gte_deriv_phi a ha]
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  have h2φ : 2 - hatSC a ≠ 0 := by linarith
  unfold bDDphi
  field_simp
  ring

lemma biasTSRN_hasDerivAt (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ε => biasTSRN a αL ε) (bTSphi (hatSC a) αL) 0 := by
  have h := (estimators_hasDerivAt a αL ha hαL).2.sub (gteEps_hasDerivAt a ha)
  refine h.congr_deriv ?_
  rw [gte_deriv_phi a ha]
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  have h2φ : 2 - hatSC a ≠ 0 := by linarith
  have h2α : 2 - αL ≠ 0 := by linarith
  unfold bTSphi
  field_simp
  ring

lemma biasCoeffDD_eq (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    biasCoeffDD a αL = bDDphi (hatSC a) :=
  (biasDD_hasDerivAt a αL ha hαL).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)

lemma biasCoeffTSRN_eq (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    biasCoeffTSRN a αL = bTSphi (hatSC a) αL :=
  (biasTSRN_hasDerivAt a αL ha hαL).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)

lemma bDDphi_neg (φ : ℝ) (h0 : 0 < φ) (h1 : φ < 1) : bDDphi φ < 0 := by
  unfold bDDphi
  apply div_neg_of_neg_of_pos
  · have : 0 < φ ^ 2 * (1 - φ) := by apply mul_pos <;> nlinarith
    linarith
  · linarith

lemma bTSphi_pos (φ αL : ℝ) (h0 : 0 < φ) (h1 : φ < 1) (hα0 : 0 < αL) (hα1 : αL < 1) :
    0 < bTSphi φ αL := by
  unfold bTSphi
  apply div_pos
  · apply mul_pos (by nlinarith) (by linarith)
  · apply mul_pos <;> linarith

lemma gteEps_zero (a : ℝ) (ha : 0 < a) : gteEps a 0 = 0 := by
  rw [gteEps_eq a 0 ha (by norm_num), hatST_eq a 0 ha (by norm_num), hatSC_eq a ha]
  simp

lemma biasDD_zero (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) : biasDD a αL 0 = 0 := by
  obtain ⟨hX0, hY0⟩ := expSC_zero a αL ha hαL
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  unfold biasDD
  rw [ddEps_eq, gteEps_zero a ha, hX0, hY0]
  have hD : a + (1 - αL) * hatSC a + αL * hatSC a ≠ 0 := by nlinarith
  have hD' : a + (1 - αL) * hatSC a + (1 + 0) * (αL * hatSC a) ≠ 0 := by
    simp only [add_zero, one_mul]; exact hD
  have h1α : 1 - αL ≠ 0 := by linarith
  field_simp
  ring

lemma biasTSRN_zero (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    biasTSRN a αL 0 = 0 := by
  obtain ⟨hX0, hY0⟩ := expSC_zero a αL ha hαL
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  unfold biasTSRN
  rw [tsrnEps_eq, gteEps_zero a ha, hX0, hY0]
  have hD : a + (1 - αL) * hatSC a + αL * hatSC a ≠ 0 := by nlinarith
  have hD' : a + (1 - αL) * hatSC a + (1 + 0) * (αL * hatSC a) ≠ 0 := by
    simp only [add_zero, one_mul]; exact hD
  have h1α : 1 - 1 / 2 * αL ≠ 0 := by linarith
  have h2α : 2 - αL ≠ 0 := by linarith
  field_simp
  ring

/-- sign of a function near `0⁺` from its derivative. -/
lemma eventually_neg_of_deriv (f : ℝ → ℝ) (f' : ℝ) (hf : HasDerivAt f f' 0) (h0 : f 0 = 0)
    (hneg : f' < 0) : ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε < 0 := by
  have ht := hf.tendsto_slope_zero_right
  have hev := ht.eventually (gt_mem_nhds hneg)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht1 ht2
  rw [h0, sub_zero, zero_add, smul_eq_mul] at ht1
  have ht2' : 0 < t := ht2
  have := (mul_neg_iff.1 ht1)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · exact absurd h1 (not_lt.2 (inv_pos.2 ht2').le)

lemma eventually_pos_of_deriv (f : ℝ → ℝ) (f' : ℝ) (hf : HasDerivAt f f' 0) (h0 : f 0 = 0)
    (hpos : 0 < f') : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < f ε := by
  have := eventually_neg_of_deriv (fun ε => -f ε) (-f') hf.neg (by simp [h0]) (by linarith)
  filter_upwards [this] with ε h
  linarith

lemma exists_delta_of_eventually (P : ℝ → Prop) (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), P ε) :
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, P ε := by
  rcases (nhdsGT_basis (0:ℝ)).eventually_iff.1 h with ⟨δ, hδ, hP⟩
  exact ⟨δ, hδ, fun ε hε => hP hε⟩

theorem theorem_2_proof (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun ε => biasDD a αL ε) (biasCoeffDD a αL) (Set.Ici 0) 0 ∧
    biasCoeffDD a αL < 0 ∧
    (∀ αL' ∈ Set.Ioo (0 : ℝ) 1, biasCoeffDD a αL' = biasCoeffDD a αL) ∧
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ddEps a αL ε < gteEps a ε := by
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [biasCoeffDD_eq a αL ha hαL]
    exact (biasDD_hasDerivAt a αL ha hαL).hasDerivWithinAt
  · rw [biasCoeffDD_eq a αL ha hαL]; exact bDDphi_neg _ hφ0 hφ1
  · intro αL' hαL'
    rw [biasCoeffDD_eq a αL ha hαL, biasCoeffDD_eq a αL' ha hαL']
  · apply exists_delta_of_eventually
    have := eventually_neg_of_deriv _ _ (biasDD_hasDerivAt a αL ha hαL) (biasDD_zero a αL ha hαL)
      (bDDphi_neg _ hφ0 hφ1)
    filter_upwards [this] with ε h
    unfold biasDD at h
    linarith

theorem theorem_3_proof (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun ε => biasTSRN a αL ε) (biasCoeffTSRN a αL) (Set.Ici 0) 0 ∧
    0 < biasCoeffTSRN a αL ∧
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, gteEps a ε < tsrnEps a αL ε := by
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  have hpos := bTSphi_pos _ αL hφ0 hφ1 hαL.1 hαL.2
  refine ⟨?_, ?_, ?_⟩
  · rw [biasCoeffTSRN_eq a αL ha hαL]
    exact (biasTSRN_hasDerivAt a αL ha hαL).hasDerivWithinAt
  · rw [biasCoeffTSRN_eq a αL ha hαL]; exact hpos
  · apply exists_delta_of_eventually
    have := eventually_pos_of_deriv _ _ (biasTSRN_hasDerivAt a αL ha hαL)
      (biasTSRN_zero a αL ha hαL) hpos
    filter_upwards [this] with ε h
    unfold biasTSRN at h
    linarith

end DoubleDiagonal


open DoubleDiagonal


theorem solution (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun ε => biasDD a αL ε) (biasCoeffDD a αL) (Set.Ici 0) 0 ∧
    biasCoeffDD a αL < 0 ∧
    (∀ αL' ∈ Set.Ioo (0 : ℝ) 1, biasCoeffDD a αL' = biasCoeffDD a αL) ∧
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ddEps a αL ε < gteEps a ε :=
  theorem_2_proof a αL ha hαL
