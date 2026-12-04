-- Prove2me | solution 1 for UninformedMG.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:41:37.748637+00:00
-- url     : https://prove2.me/submissions/f4bcb3d7-312a-4430-898a-65bf8e887137

import Mathlib
import Definitions.hex_d2.hex_d7.Def_UninformedMG_grid
import Definitions.hex_9b.hex_7b.Def_UninformedMG_Run
import Definitions.hex_cb.hex_09.Def_UninformedMG_potQ
import Theorems.hex_1f.hex_6b.Thm_UninformedMG_lemma_B_1

section
namespace UninformedMG

namespace Dev.Common

open MeasureTheory

variable {H : ℕ} {G : Game H} {V : CandClass G} {K : ℕ} {lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {I : Interaction G K Ω P}

lemma run_joint (R : Run V lam I) (j : Fin (K + 1)) (ω : Ω) : IsJoint V (R.w j ω) (R.pi j ω) := by
  induction j using Fin.cases with
  | zero =>
    rw [R.init_w, R.init_pi]
    have h1 : (0:ℝ) < Fintype.card V.C := by exact_mod_cast Fintype.card_pos
    refine ⟨⟨fun _ => by unfold unifW; positivity, ?_⟩, fun h s v => ⟨fun _ => by
      unfold unifPi; positivity, ?_⟩⟩
    · unfold unifW
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self h1.ne']
    · have h2 : (0:ℝ) < Fintype.card (G.Act h) := by exact_mod_cast Fintype.card_pos
      unfold unifPi
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self h2.ne']
  | succ k => exact R.update_joint k ω

end Dev.Common

end UninformedMG
end

section
namespace UninformedMG

namespace Dev.Prob

open MeasureTheory

section General

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Evaluating a measurable family at a measurable finite-valued index. -/
lemma meas_sel {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (X : Ω → ι) (hX : Measurable X) (f : ι → Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) : Measurable (fun ω => f (X ω) ω) := by
  have e : (fun ω => f (X ω) ω) = fun ω => ∑ i, if X ω = i then f i ω else 0 := by
    funext ω
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [e]
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact Measurable.ite (hX (measurableSet_singleton i)) (hf i) measurable_const

lemma integrable_bdd {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall (fun ω => by
    rw [Real.norm_eq_abs]; exact h ω))

end General

section Step

variable {H K : ℕ} {G : Game H} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (I : Interaction G K Ω P)

lemma filt_mono {k k' : Fin K} {h h' : Fin (H + 1)} (hh : k < k' ∨ k = k' ∧ h ≤ h') :
    I.filt (toLex (k, h)) ≤ I.filt (toLex (k', h')) := by
  apply I.filt.mono
  rw [Prod.Lex.toLex_le_toLex]
  exact hh

/-- The one-step law, integrated against a bounded function of the next draw whose coefficients
are known at time `(k, h)`. -/
lemma step_expect [IsProbabilityMeasure P] (k : Fin K) (h : Fin H)
    (f : G.Act h → G.Opp h → G.St h.succ → Ω → ℝ)
    (hf : ∀ a b s', Measurable[I.filt (toLex (k, h.castSucc))] (f a b s'))
    (C : ℝ) (hC : ∀ a b s' ω, |f a b s' ω| ≤ C) :
    P[fun ω => f (I.act k h ω) (I.opp k h ω) (I.st k h.succ ω) ω | I.filt (toLex (k, h.castSucc))]
      =ᵐ[P] fun ω => ∑ a, ∑ b, ∑ s',
        (I.lpol k ω h (I.st k h.castSucc ω) a * I.opol k ω h (I.st k h.castSucc ω) b *
          G.trans h (I.st k h.castSucc ω) a b s') * f a b s' ω := by
  classical
  set E : G.Act h × G.Opp h × G.St h.succ → Set Ω :=
    fun p => {ω | I.act k h ω = p.1 ∧ I.opp k h ω = p.2.1 ∧ I.st k h.succ ω = p.2.2} with hE
  have hEm : ∀ p, MeasurableSet (E p) := by
    intro p
    have h1 : Measurable (I.act k h) := (I.act_meas k h).mono (I.filt.le _) le_rfl
    have h2 : Measurable (I.opp k h) := (I.opp_meas k h).mono (I.filt.le _) le_rfl
    have h3 : Measurable (I.st k h.succ) := (I.st_meas k h.succ).mono (I.filt.le _) le_rfl
    exact (h1 (measurableSet_singleton p.1)).inter
      ((h2 (measurableSet_singleton p.2.1)).inter (h3 (measurableSet_singleton p.2.2)))
  set χ : G.Act h × G.Opp h × G.St h.succ → Ω → ℝ := fun p => (E p).indicator (fun _ => (1:ℝ))
    with hχ
  have hχi : ∀ p, Integrable (χ p) P := fun p => (integrable_const (1:ℝ)).indicator (hEm p)
  have hfm : ∀ p : G.Act h × G.Opp h × G.St h.succ, Measurable (f p.1 p.2.1 p.2.2) :=
    fun p => (hf _ _ _).mono (I.filt.le _) le_rfl
  have hfχi : ∀ p, Integrable (f p.1 p.2.1 p.2.2 * χ p) P := by
    intro p
    refine integrable_bdd ((hfm p).mul (measurable_const.indicator (hEm p))) C (fun ω => ?_)
    rw [Pi.mul_apply, abs_mul]
    have h1 : |χ p ω| ≤ 1 := by
      simp only [hχ, Set.indicator_apply]
      split_ifs <;> simp
    have := mul_le_mul (hC p.1 p.2.1 p.2.2 ω) h1 (abs_nonneg _)
      (le_trans (abs_nonneg _) (hC p.1 p.2.1 p.2.2 ω))
    simpa using this
  have e : (fun ω => f (I.act k h ω) (I.opp k h ω) (I.st k h.succ ω) ω)
      = ∑ p, f p.1 p.2.1 p.2.2 * χ p := by
    funext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (I.act k h ω, I.opp k h ω, I.st k h.succ ω)]
    · have : ω ∈ E (I.act k h ω, I.opp k h ω, I.st k h.succ ω) := ⟨rfl, rfl, rfl⟩
      simp [hχ, Set.indicator_of_mem this]
    · intro p _ hp
      have : ω ∉ E p := by
        rintro ⟨h1, h2, h3⟩
        exact hp (by rw [h1, h2, h3])
      simp [hχ, Set.indicator_of_notMem this]
    · simp
  rw [e]
  refine (condExp_finsetSum (fun p _ => hfχi p) _).trans ?_
  have h2 : ∀ p, P[f p.1 p.2.1 p.2.2 * χ p | I.filt (toLex (k, h.castSucc))] =ᵐ[P] fun ω =>
      (I.lpol k ω h (I.st k h.castSucc ω) p.1 * I.opol k ω h (I.st k h.castSucc ω) p.2.1 *
        G.trans h (I.st k h.castSucc ω) p.1 p.2.1 p.2.2) * f p.1 p.2.1 p.2.2 ω := by
    intro p
    have h3 : P[f p.1 p.2.1 p.2.2 * χ p | I.filt (toLex (k, h.castSucc))]
        =ᵐ[P] f p.1 p.2.1 p.2.2 * P[χ p | I.filt (toLex (k, h.castSucc))] :=
      condExp_mul_of_stronglyMeasurable_left (hf _ _ _).stronglyMeasurable (hfχi p) (hχi p)
    have h4 := I.step_law k h p.1 p.2.1 p.2.2
    filter_upwards [h3, h4] with ω h3 h4
    rw [h3, Pi.mul_apply, mul_comm]
    congr 1
  have h5 : ∀ᵐ ω ∂P, ∀ p, (P[f p.1 p.2.1 p.2.2 * χ p | I.filt (toLex (k, h.castSucc))]) ω =
      (I.lpol k ω h (I.st k h.castSucc ω) p.1 * I.opol k ω h (I.st k h.castSucc ω) p.2.1 *
        G.trans h (I.st k h.castSucc ω) p.1 p.2.1 p.2.2) * f p.1 p.2.1 p.2.2 ω :=
    ae_all_iff.2 h2
  filter_upwards [h5] with ω hω
  rw [Finset.sum_apply]
  simp only [hω]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_prod_type]

end Step

end Dev.Prob

end UninformedMG
end

section
namespace UninformedMG

namespace Dev.B2

lemma exp_le_quad (t : ℝ) (ht : t ≤ 1) : Real.exp t ≤ 1 + t + t ^ 2 := by
  by_cases h : -1 ≤ t
  · have := Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨h, ht⟩)
    linarith [le_abs_self (Real.exp t - 1 - t)]
  · have h1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith

/-- The deterministic one-step inequality behind Lemma B.2. -/
lemma det {α β γ ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] [Fintype ι]
    (lam : ℝ) (hlam : 0 < lam) (w q y : ι → ℝ) (π : ι → α → ℝ) (μ : α → ℝ) (ν : β → ℝ)
    (Pr : α → β → γ → ℝ) (c : ι → α → β → γ → ℝ)
    (hw : ∀ v, 0 < w v) (hq0 : ∀ v, 0 ≤ q v) (hfeas : ∀ v, lam * q v ≤ w v)
    (hπ0 : ∀ v a, 0 ≤ π v a) (hπ1 : ∀ v, ∑ a, π v a = 1)
    (hμ : ∀ a, μ a = ∑ v, q v * π v a) (hμ0 : ∀ a, 0 < μ a) (hμ1 : ∑ a, μ a = 1)
    (hν0 : ∀ b, 0 ≤ ν b) (hν1 : ∑ b, ν b = 1)
    (hP0 : ∀ a b s, 0 ≤ Pr a b s) (hP1 : ∀ a b, ∑ s, Pr a b s = 1)
    (hc0 : ∀ v a b s, 0 ≤ c v a b s) (hc1 : ∀ v a b s, c v a b s ≤ 1)
    (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ v, y v ≤ 1) :
    ∑ a, ∑ b, ∑ s, (μ a * ν b * Pr a b s) * (∑ v, w v * ((∑ a', π v a' * Real.exp (-lam *
        (q v / w v * ((if a = a' then (1:ℝ) else 0) / (μ a' + lam * q v / w v) * c v a b s
          - y v)))) - 1)) ≤
      -lam * ∑ v, q v * ((∑ a, π v a * ∑ b, ν b * ∑ s, Pr a b s * c v a b s) - y v)
        + lam ^ 2 * (2 * ∑ v, q v ^ 2 / w v * (1 + ∑ a, π v a / μ a)) := by
  set p : α → β → γ → ℝ := fun a b s => μ a * ν b * Pr a b s with hp
  set g : ι → α → α → β → γ → ℝ := fun v a' a b s =>
    q v / w v * ((if a = a' then (1:ℝ) else 0) / (μ a' + lam * q v / w v) * c v a b s - y v)
    with hg
  set Y : ι → α → ℝ := fun v a => ∑ b, ν b * ∑ s, Pr a b s * c v a b s with hY
  have hp0 : ∀ a b s, 0 ≤ p a b s := fun a b s =>
    mul_nonneg (mul_nonneg (hμ0 a).le (hν0 b)) (hP0 a b s)
  have hp1 : ∑ a, ∑ b, ∑ s, p a b s = 1 := by
    simp only [hp, ← Finset.mul_sum, hP1, mul_one, hν1, hμ1]
  have hY0 : ∀ v a, 0 ≤ Y v a := fun v a => Finset.sum_nonneg (fun b _ =>
    mul_nonneg (hν0 b) (Finset.sum_nonneg (fun s _ => mul_nonneg (hP0 a b s) (hc0 v a b s))))
  have avg1 : ∀ a b (f : γ → ℝ), (∀ s, f s ≤ 1) → ∑ s, Pr a b s * f s ≤ 1 := by
    intro a b f hf
    calc ∑ s, Pr a b s * f s ≤ ∑ s, Pr a b s := Finset.sum_le_sum (fun s _ =>
          mul_le_of_le_one_right (hP0 a b s) (hf s))
      _ = 1 := hP1 a b
  have avg2 : ∀ (f : β → ℝ), (∀ b, f b ≤ 1) → ∑ b, ν b * f b ≤ 1 := by
    intro f hf
    calc ∑ b, ν b * f b ≤ ∑ b, ν b := Finset.sum_le_sum (fun b _ =>
          mul_le_of_le_one_right (hν0 b) (hf b))
      _ = 1 := hν1
  have hY1 : ∀ v a, Y v a ≤ 1 := fun v a => avg2 _ (fun b => avg1 a b _ (fun s => hc1 v a b s))
  -- expectations over the draw of quantities supported on `a = a'`
  have hsupp : ∀ (a' : α) (F : β → γ → ℝ),
      ∑ a, ∑ b, ∑ s, p a b s * ((if a = a' then (1:ℝ) else 0) * F b s)
        = μ a' * ∑ b, ν b * ∑ s, Pr a' b s * F b s := by
    intro a' F
    rw [Finset.sum_eq_single a']
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      simp only [hp, if_true]
      ring
    · intro a _ ha
      simp [ha]
    · simp
  have hkey : ∀ v a', ∑ a, ∑ b, ∑ s, p a b s * (Real.exp (-lam * g v a' a b s) - 1) ≤
      -lam * (Y v a' - y v) * (q v / w v) +
        lam ^ 2 * (q v / w v) ^ 2 * (2 / μ a' + 1) := by
    intro v a'
    set η := lam * q v / w v with hη
    have hη0 : 0 ≤ η := div_nonneg (mul_nonneg hlam.le (hq0 v)) (hw v).le
    have hη1 : η ≤ 1 := (div_le_one (hw v)).2 (hfeas v)
    set d := μ a' + η with hd
    have hd0 : 0 < d := add_pos_of_pos_of_nonneg (hμ0 a') hη0
    have hlg : ∀ a b s, -lam * g v a' a b s ≤ 1 := by
      intro a b s
      have h1 : 0 ≤ (if a = a' then (1:ℝ) else 0) / d * c v a b s := by
        refine mul_nonneg (div_nonneg ?_ hd0.le) (hc0 v a b s)
        split_ifs <;> norm_num
      have e : -lam * g v a' a b s =
          η * y v - η * ((if a = a' then (1:ℝ) else 0) / d * c v a b s) := by
        simp only [hg, hη, ← hd]
        rw [show μ a' + lam * q v / w v = d from rfl]
        ring
      rw [e]
      have h2 := mul_le_one₀ hη1 (hy0 v) (hy1 v)
      have h3 := mul_nonneg hη0 h1
      linarith
    set X : α → β → γ → ℝ := fun a b s => (if a = a' then (1:ℝ) else 0) / d * c v a b s with hX
    have hX0 : ∀ a b s, 0 ≤ X a b s := by
      intro a b s
      refine mul_nonneg (div_nonneg ?_ hd0.le) (hc0 v a b s)
      split_ifs <;> norm_num
    have hgX : ∀ a b s, g v a' a b s = q v / w v * (X a b s - y v) := fun a b s => rfl
    have h1 : ∀ a b s, p a b s * (Real.exp (-lam * g v a' a b s) - 1) ≤
        p a b s * (-lam * (q v / w v) * (X a b s - y v)
          + lam ^ 2 * (q v / w v) ^ 2 * (X a b s ^ 2 + y v ^ 2)) := by
      intro a b s
      refine mul_le_mul_of_nonneg_left ?_ (hp0 a b s)
      have h2 := exp_le_quad _ (hlg a b s)
      have h3 : (X a b s - y v) ^ 2 ≤ X a b s ^ 2 + y v ^ 2 := by
        nlinarith [mul_nonneg (hX0 a b s) (hy0 v)]
      have h4 : (-lam * g v a' a b s) ^ 2 =
          lam ^ 2 * (q v / w v) ^ 2 * (X a b s - y v) ^ 2 := by
        rw [hgX]; ring
      have h5 := mul_le_mul_of_nonneg_left h3
        (mul_nonneg (sq_nonneg lam) (sq_nonneg (q v / w v)))
      have h6 : -lam * g v a' a b s = -lam * (q v / w v) * (X a b s - y v) := by
        rw [hgX]; ring
      linarith
    refine le_trans (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
      Finset.sum_le_sum (fun s _ => h1 a b s)))) ?_
    -- first and second moments
    have hEX : ∑ a, ∑ b, ∑ s, p a b s * X a b s = μ a' * Y v a' / d := by
      have e : ∀ a b s, p a b s * X a b s =
          p a b s * ((if a = a' then (1:ℝ) else 0) * (c v a' b s / d)) := by
        intro a b s
        by_cases h : a = a'
        · subst h; simp only [hX]; ring
        · simp [hX, h]
      simp only [e]
      rw [hsupp a' (fun b s => c v a' b s / d), mul_div_assoc]
      congr 1
      simp only [hY, Finset.sum_div]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl (fun s _ => by ring)
    have hEX2 : ∑ a, ∑ b, ∑ s, p a b s * X a b s ^ 2 ≤ 1 / μ a' := by
      have e : ∀ a b s, p a b s * X a b s ^ 2 =
          p a b s * ((if a = a' then (1:ℝ) else 0) * (c v a' b s ^ 2 / d ^ 2)) := by
        intro a b s
        by_cases h : a = a'
        · subst h; simp only [hX, if_true]; ring
        · simp [hX, h]
      simp only [e]
      rw [hsupp a' (fun b s => c v a' b s ^ 2 / d ^ 2)]
      have h2 : ∑ b, ν b * ∑ s, Pr a' b s * (c v a' b s ^ 2 / d ^ 2) ≤ 1 / d ^ 2 := by
        have : ∑ b, ν b * ∑ s, Pr a' b s * (c v a' b s ^ 2 / d ^ 2)
            = (∑ b, ν b * ∑ s, Pr a' b s * c v a' b s ^ 2) / d ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [mul_div_assoc, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl (fun s _ => by ring)
        rw [this]
        refine div_le_div_of_nonneg_right (avg2 _ (fun b => avg1 a' b _ (fun s => ?_)))
          (sq_nonneg _)
        exact pow_le_one₀ (hc0 _ _ _ _) (hc1 _ _ _ _)
      refine le_trans (mul_le_mul_of_nonneg_left h2 (hμ0 a').le) ?_
      have hμd : μ a' ≤ d := by linarith
      rw [mul_one_div, div_le_div_iff₀ (pow_pos hd0 2) (hμ0 a'), one_mul]
      have := mul_le_mul hμd hμd (hμ0 a').le hd0.le
      nlinarith
    have hsum : ∑ a, ∑ b, ∑ s, p a b s * (-lam * (q v / w v) * (X a b s - y v)
          + lam ^ 2 * (q v / w v) ^ 2 * (X a b s ^ 2 + y v ^ 2))
        = -lam * (q v / w v) * ((∑ a, ∑ b, ∑ s, p a b s * X a b s) - y v)
          + lam ^ 2 * (q v / w v) ^ 2 * ((∑ a, ∑ b, ∑ s, p a b s * X a b s ^ 2) + y v ^ 2) := by
      have e : ∀ a b s, p a b s * (-lam * (q v / w v) * (X a b s - y v)
            + lam ^ 2 * (q v / w v) ^ 2 * (X a b s ^ 2 + y v ^ 2))
          = (-lam * (q v / w v)) * (p a b s * X a b s)
            + (lam ^ 2 * (q v / w v) ^ 2) * (p a b s * X a b s ^ 2)
            + (lam * (q v / w v) * y v + lam ^ 2 * (q v / w v) ^ 2 * y v ^ 2) * p a b s :=
        fun a b s => by ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hp1]
      ring
    rw [hsum, hEX]
    have hqw : 0 ≤ q v / w v := div_nonneg (hq0 v) (hw v).le
    have hbias : Y v a' - η / μ a' ≤ μ a' * Y v a' / d := by
      have h2 : μ a' * Y v a' / d = Y v a' - η * Y v a' / d := by
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hd0.ne', hd]
        ring
      have h3 : η * Y v a' / d ≤ η / μ a' := by
        refine le_trans (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hη0 (hY1 v a')) hd0.le) ?_
        exact div_le_div_of_nonneg_left hη0 (hμ0 a') (by linarith)
      linarith
    have h7 := mul_le_mul_of_nonneg_left hbias (mul_nonneg hlam.le hqw)
    have h8 : lam * (q v / w v) * (η / μ a') = lam ^ 2 * (q v / w v) ^ 2 * (1 / μ a') := by
      rw [hη]; ring
    have hy2 : y v ^ 2 ≤ 1 := pow_le_one₀ (hy0 v) (hy1 v)
    have h9 := mul_le_mul_of_nonneg_left (add_le_add hEX2 hy2)
      (mul_nonneg (sq_nonneg lam) (sq_nonneg (q v / w v)))
    have h10 : (2:ℝ) / μ a' = 1 / μ a' + 1 / μ a' := by ring
    rw [h10]
    nlinarith
  -- assemble
  have hL : ∑ a, ∑ b, ∑ s, p a b s *
        (∑ v, w v * ((∑ a', π v a' * Real.exp (-lam * g v a' a b s)) - 1))
      = ∑ v, ∑ a', w v * π v a' * ∑ a, ∑ b, ∑ s, p a b s * (Real.exp (-lam * g v a' a b s) - 1) := by
    have e : ∀ a b s v, (∑ a', π v a' * Real.exp (-lam * g v a' a b s)) - 1
        = ∑ a', π v a' * (Real.exp (-lam * g v a' a b s) - 1) := by
      intro a b s v
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hπ1]
    simp only [e, Finset.mul_sum]
    calc ∑ a, ∑ b, ∑ s, ∑ v, ∑ a', p a b s * (w v * (π v a' * (Real.exp (-lam * g v a' a b s) - 1)))
        = ∑ v, ∑ a', ∑ a, ∑ b, ∑ s,
            p a b s * (w v * (π v a' * (Real.exp (-lam * g v a' a b s) - 1))) := by
          simp only [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv
            ⟨fun x => (x.2.2.2.1, x.2.2.2.2, x.1, x.2.1, x.2.2.1),
             fun x => (x.2.2.1, x.2.2.2.1, x.2.2.2.2, x.1, x.2.1),
             fun x => rfl, fun x => rfl⟩ _ _ (fun x => rfl)
      _ = _ := by
          refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun a' _ =>
            Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
            Finset.sum_congr rfl (fun s _ => by ring)))))
  change ∑ a, ∑ b, ∑ s, p a b s *
      (∑ v, w v * ((∑ a', π v a' * Real.exp (-lam * g v a' a b s)) - 1)) ≤
    -lam * ∑ v, q v * ((∑ a, π v a * Y v a) - y v)
      + lam ^ 2 * (2 * ∑ v, q v ^ 2 / w v * (1 + ∑ a, π v a / μ a))
  rw [hL]
  have h1 : ∑ v, ∑ a', w v * π v a' * ∑ a, ∑ b, ∑ s, p a b s * (Real.exp (-lam * g v a' a b s) - 1)
      ≤ ∑ v, ∑ a', (-lam * (q v * (π v a' * (Y v a' - y v)))
          + lam ^ 2 * (q v ^ 2 / w v * (π v a' * (2 / μ a' + 1)))) := by
    refine Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun a' _ => ?_))
    refine le_trans (mul_le_mul_of_nonneg_left (hkey v a')
      (mul_nonneg (hw v).le (hπ0 v a'))) (le_of_eq ?_)
    have := (hw v).ne'
    field_simp
  refine le_trans h1 ?_
  simp only [Finset.sum_add_distrib]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have e : (∑ a, π v a * Y v a) - y v = ∑ a, π v a * (Y v a - y v) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
    rw [e, Finset.mul_sum, Finset.mul_sum]
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun v _ => ?_)
    have e : ∑ a', lam ^ 2 * (q v ^ 2 / w v * (π v a' * (2 / μ a' + 1)))
        = lam ^ 2 * (q v ^ 2 / w v * (2 * (∑ a, π v a / μ a) + 1)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 2
      have e2 : ∀ a, π v a * (2 / μ a + 1) = 2 * (π v a / μ a) + π v a := fun a => by ring
      simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum, hπ1]
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h2 : 0 ≤ q v ^ 2 / w v := div_nonneg (sq_nonneg _) (hw v).le
    have h3 := mul_le_mul_of_nonneg_left
      (show 2 * (∑ a, π v a / μ a) + 1 ≤ 2 * (1 + ∑ a, π v a / μ a) by linarith) h2
    linarith

end Dev.B2

open MeasureTheory Dev.B2 Dev.Prob Dev.Common in
theorem chk_lemma_B_2 {H K : ℕ} (hH : 2 ≤ H) (hK : 1 ≤ K) (G : Game H) (A : ℕ)
    (hA : ∀ h, Fintype.card (G.Act h) ≤ A)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (I : Interaction G K Ω P)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / (2 * (G.numStates : ℝ)))
    (R : Run (grid G K) lam I) (k : Fin K) (h : Fin H) :
    ∀ᵐ ω ∂P,
      (P[fun ω' => ∑ v, R.w k.castSucc ω' v *
          (Mk (grid G K) lam (R.pi k.castSucc ω') (R.g k ω') h (I.st k h.castSucc ω') v - 1)
          | I.filt (toLex (k, h.castSucc))]) ω ≤
        -lam * ∑ v, R.q k ω h (I.st k h.castSucc ω) v *
            (∑ a, R.pi k.castSucc ω h (I.st k h.castSucc ω) v a *
                Ytab G (I.opol k ω) ((grid G K).val v) h (I.st k h.castSucc ω) a -
              (grid G K).val v h.castSucc (I.st k h.castSucc ω)) +
          lam ^ 2 * Jbar (grid G K) (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) h
            (I.st k h.castSucc ω) := by
  have hHr : (0:ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hKr : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hHK : (0:ℝ) < (H:ℝ) * K := mul_pos hHr hKr
  -- facts about the run
  have hpos := fun ω => lemma_B_1 hH hK G A hA I lam hlam0 hlam R ω k
  have hw0 : ∀ ω v, 0 < R.w k.castSucc ω v := fun ω v => (hpos ω).1 _ v
  have hπ0 : ∀ ω h s v a, 0 < R.pi k.castSucc ω h s v a := fun ω => (hpos ω).2.1 _
  have hjoint := fun ω => run_joint R k.castSucc ω
  have hfeas := fun ω => R.q_feasible k ω
  -- grid bounds
  have hbd : ∀ (h' : Fin (H + 1)) (n : GridPt G K) (s : G.St h'),
      0 ≤ gridVal G K n h' s ∧ gridVal G K n h' s ≤ ((H:ℝ) - h'.val) / H := by
    intro h' n s
    refine ⟨by unfold gridVal; positivity, ?_⟩
    have h1 : (n h' s).val ≤ K * (H - h'.val) := by
      have h2 := (n h' s).isLt
      have h3 : gridBound H K h' ≤ K * (H - h'.val) := by
        unfold gridBound
        split_ifs <;> omega
      omega
    have h4 : h'.val ≤ H := Nat.lt_succ_iff.1 h'.isLt
    have h5 : ((n h' s).val : ℝ) ≤ (K:ℝ) * ((H:ℝ) - h'.val) := by
      have : (((n h' s).val : ℕ) : ℝ) ≤ ((K * (H - h'.val) : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [Nat.cast_sub h4] using this
    unfold gridVal
    rw [div_le_div_iff₀ hHK hHr]
    have := mul_le_mul_of_nonneg_right h5 hHr.le
    linarith
  have hc : ∀ (n : GridPt G K) (s : G.St h.castSucc) (a : G.Act h) (b : G.Opp h)
      (s' : G.St h.succ), 0 ≤ G.loss h s a b / (H:ℝ) + gridVal G K n h.succ s' ∧
        G.loss h s a b / (H:ℝ) + gridVal G K n h.succ s' ≤ 1 := by
    intro n s a b s'
    have h1 := hbd h.succ n s'
    have h2 : G.loss h s a b / (H:ℝ) ≤ 1 / H :=
      div_le_div_of_nonneg_right (G.loss_le_one _ _ _ _) hHr.le
    refine ⟨add_nonneg (div_nonneg (G.loss_nonneg _ _ _ _) hHr.le) h1.1, ?_⟩
    have h3 : 1 / (H:ℝ) + ((H:ℝ) - h.succ.val) / H ≤ 1 := by
      rw [← add_div, div_le_one hHr, Fin.val_succ]
      push_cast
      have : (0:ℝ) ≤ h.val := Nat.cast_nonneg _
      linarith
    linarith [h1.2]
  have hy : ∀ (n : GridPt G K) (s : G.St h.castSucc),
      0 ≤ gridVal G K n h.castSucc s ∧ gridVal G K n h.castSucc s ≤ 1 := by
    intro n s
    have h1 := hbd h.castSucc n s
    refine ⟨h1.1, le_trans h1.2 ?_⟩
    rw [div_le_one hHr]
    have : (0:ℝ) ≤ h.castSucc.val := Nat.cast_nonneg _
    linarith
  -- the integrand as a function of the next draw
  set F : G.St h.castSucc → G.Act h → G.Opp h → G.St h.succ → Ω → ℝ := fun s a b s' ω =>
    ∑ v : GridPt G K, R.w k.castSucc ω v *
      ((∑ a' : G.Act h, R.pi k.castSucc ω h s v a' * Real.exp (-lam *
        (R.q k ω h s v / R.w k.castSucc ω v *
          ((if a = a' then (1:ℝ) else 0) /
              (mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a' +
                lam * R.q k ω h s v / R.w k.castSucc ω v) *
              (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s')
            - gridVal G K v h.castSucc s)))) - 1) with hF
  set f : G.Act h → G.Opp h → G.St h.succ → Ω → ℝ :=
    fun a b s' ω => F (I.st k h.castSucc ω) a b s' ω with hf
  have hFm : ∀ s a b s', Measurable[I.filt (toLex (k, h.castSucc))] (F s a b s') := by
    intro s a b s'
    have hle : I.filt (toLex (k, 0)) ≤ I.filt (toLex (k, h.castSucc)) :=
      filt_mono I (Or.inr ⟨rfl, Fin.zero_le _⟩)
    have mw : ∀ v, Measurable[I.filt (toLex (k, h.castSucc))] (fun ω => R.w k.castSucc ω v) :=
      fun v => ((measurable_pi_apply v).comp (R.w_meas k)).mono hle le_rfl
    have mπ : ∀ v a, Measurable[I.filt (toLex (k, h.castSucc))]
        (fun ω => R.pi k.castSucc ω h s v a) := fun v a =>
      ((measurable_pi_apply a).comp ((measurable_pi_apply v).comp ((measurable_pi_apply s).comp
        ((measurable_pi_apply h).comp (R.pi_meas k))))).mono hle le_rfl
    have mq : ∀ v, Measurable[I.filt (toLex (k, h.castSucc))] (fun ω => R.q k ω h s v) :=
      fun v => ((measurable_pi_apply v).comp ((measurable_pi_apply s).comp
        ((measurable_pi_apply h).comp (R.q_meas k)))).mono hle le_rfl
    have mμ : ∀ a, Measurable[I.filt (toLex (k, h.castSucc))]
        (fun ω => mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a) := by
      intro a
      unfold mixPol
      exact Finset.measurable_sum _ (fun v _ => (mq v).mul (mπ v a))
    refine Finset.measurable_sum _ (fun v _ => (mw v).mul (Measurable.sub ?_ measurable_const))
    refine Finset.measurable_sum _ (fun a' _ => (mπ v a').mul (Real.measurable_exp.comp ?_))
    refine measurable_const.mul (((mq v).div (mw v)).mul (Measurable.sub ?_ measurable_const))
    exact (measurable_const.div ((mμ a').add ((measurable_const.mul (mq v)).div (mw v)))).mul
      measurable_const
  have hfm : ∀ a b s', Measurable[I.filt (toLex (k, h.castSucc))] (f a b s') := by
    intro a b s'
    exact @meas_sel Ω (I.filt (toLex (k, h.castSucc))) _ _ _ _ _ _
      (I.st_meas k h.castSucc) (fun s => F s a b s') (fun s => hFm s a b s')
  -- positivity of the mixture policy
  have hμ0 : ∀ ω s a, 0 < mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a := by
    intro ω s a
    have hq := (hfeas ω).1 h s
    have : ∃ v, 0 < R.q k ω h s v := by
      by_contra hc
      have h0 : ∀ v, R.q k ω h s v = 0 := fun v =>
        le_antisymm (not_lt.1 (fun hv => hc ⟨v, hv⟩)) (hq.1 v)
      have := hq.2
      simp [h0] at this
    obtain ⟨v, hv⟩ := this
    exact Finset.sum_pos' (fun u _ => mul_nonneg (hq.1 u) (hπ0 _ _ _ _ _).le)
      ⟨v, Finset.mem_univ _, mul_pos hv (hπ0 _ _ _ _ _)⟩
  have hfb : ∀ a b s' ω, |f a b s' ω| ≤ Real.exp 1 + 1 := by
    intro a b s' ω
    set s := I.st k h.castSucc ω with hs
    have hM : ∀ v : GridPt G K, ∀ X : ℝ, X ∈ Set.range (fun _ : Unit => X) → True := fun _ _ _ => trivial
    have key : ∀ v : GridPt G K, |(∑ a' : G.Act h, R.pi k.castSucc ω h s v a' * Real.exp (-lam *
        (R.q k ω h s v / R.w k.castSucc ω v *
          ((if a = a' then (1:ℝ) else 0) /
              (mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a' +
                lam * R.q k ω h s v / R.w k.castSucc ω v) *
              (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s')
            - gridVal G K v h.castSucc s)))) - 1| ≤ Real.exp 1 + 1 := by
      intro v
      set η := lam * R.q k ω h s v / R.w k.castSucc ω v with hη
      have hq0 : 0 ≤ R.q k ω h s v := ((hfeas ω).1 h s).1 v
      have hη0 : 0 ≤ η := div_nonneg (mul_nonneg hlam0.le hq0) (hw0 _ _).le
      have hη1 : η ≤ 1 := (div_le_one (hw0 _ _)).2 ((hfeas ω).2.2 h s v)
      have hS0 : 0 ≤ ∑ a' : G.Act h, R.pi k.castSucc ω h s v a' * Real.exp (-lam *
          (R.q k ω h s v / R.w k.castSucc ω v *
            ((if a = a' then (1:ℝ) else 0) /
                (mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a' + η) *
                (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s')
              - gridVal G K v h.castSucc s))) :=
        Finset.sum_nonneg (fun a' _ => mul_nonneg (hπ0 _ _ _ _ _).le (Real.exp_pos _).le)
      have hS1 : ∑ a' : G.Act h, R.pi k.castSucc ω h s v a' * Real.exp (-lam *
          (R.q k ω h s v / R.w k.castSucc ω v *
            ((if a = a' then (1:ℝ) else 0) /
                (mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a' + η) *
                (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s')
              - gridVal G K v h.castSucc s))) ≤ Real.exp 1 := by
        have e1 : ∑ a' : G.Act h, R.pi k.castSucc ω h s v a' * Real.exp 1 = Real.exp 1 := by
          rw [← Finset.sum_mul, ((hjoint ω).2 h s v).2, one_mul]
        refine le_trans (Finset.sum_le_sum (fun a' _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 ?_) (hπ0 _ _ _ _ _).le)) e1.le
        set X := (if a = a' then (1:ℝ) else 0) /
          (mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a' + η) *
            (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s') with hX
        have hX0 : 0 ≤ X := by
          refine mul_nonneg (div_nonneg ?_ (add_nonneg (hμ0 _ _ _).le hη0)) (hc v s a b s').1
          split_ifs <;> norm_num
        have e2 : -lam * (R.q k ω h s v / R.w k.castSucc ω v * (X - gridVal G K v h.castSucc s))
            = η * gridVal G K v h.castSucc s - η * X := by
          rw [hη]; ring
        rw [e2]
        have h2 := mul_le_one₀ hη1 (hy v s).1 (hy v s).2
        have h3 := mul_nonneg hη0 hX0
        linarith
      rw [abs_le]
      exact ⟨by linarith [Real.exp_pos 1], by linarith⟩
    change |∑ v : GridPt G K, R.w k.castSucc ω v * _| ≤ _
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have e1 : ∑ v : GridPt G K, R.w k.castSucc ω v * (Real.exp 1 + 1) = Real.exp 1 + 1 := by
      have : ∑ v : GridPt G K, R.w k.castSucc ω v = 1 := (hjoint ω).1.2
      exact (Finset.sum_mul _ _ _).symm.trans (by rw [this, one_mul])
    refine le_trans (Finset.sum_le_sum (fun v _ => ?_)) e1.le
    rw [abs_mul, abs_of_nonneg (hw0 ω v).le]
    exact mul_le_mul_of_nonneg_left (key v) (hw0 ω v).le
  have hstep := step_expect I k h f hfm _ hfb
  have hint : (fun ω' => ∑ v, R.w k.castSucc ω' v *
        (Mk (grid G K) lam (R.pi k.castSucc ω') (R.g k ω') h (I.st k h.castSucc ω') v - 1))
      = fun ω => f (I.act k h ω) (I.opp k h ω) (I.st k h.succ ω) ω := by
    funext ω
    change _ = ∑ v : GridPt G K, _
    refine Finset.sum_congr rfl (fun v _ => ?_)
    congr 2
    unfold Mk
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    congr 3
    have h1 : (I.traj k ω).st h.castSucc = I.st k h.castSucc ω := rfl
    have h2 : (I.traj k ω).act h = I.act k h ω := rfl
    have h3 : (I.traj k ω).st h.succ = I.st k h.succ ω := rfl
    have h4 : (I.traj k ω).loss h = G.loss h (I.st k h.castSucc ω) (I.act k h ω) (I.opp k h ω) := rfl
    simp only [Run.g, gEst, Yhat, eta, h1, h2, h3, h4, if_true, mul_one, true_and]
    rfl
  rw [hint]
  filter_upwards [hstep] with ω hω
  rw [hω]
  set s := I.st k h.castSucc ω with hs
  have hplay : I.lpol k ω h s = mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s := by
    rw [R.play k ω]
  have hmu1 : ∑ a, mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a = 1 := by
    rw [← hplay]
    exact (I.lpol_valid k ω h s).2
  have := det (α := G.Act h) (β := G.Opp h) (γ := G.St h.succ) (ι := GridPt G K) lam hlam0
    (R.w k.castSucc ω) (R.q k ω h s) (fun v => gridVal G K v h.castSucc s)
    (R.pi k.castSucc ω h s) (mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s)
    (I.opol k ω h s) (G.trans h s)
    (fun v a b s' => G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s')
    (hw0 ω) (((hfeas ω).1 h s).1) ((hfeas ω).2.2 h s) (fun v a => (hπ0 _ _ _ _ _).le)
    (fun v => ((hjoint ω).2 h s v).2) (fun a => rfl) (hμ0 ω s) hmu1
    ((I.opol_valid k ω h s).1) ((I.opol_valid k ω h s).2) (G.trans_nonneg h s)
    (G.trans_sum h s) (fun v a b s' => (hc v s a b s').1) (fun v a b s' => (hc v s a b s').2)
    (fun v => (hy v s).1) (fun v => (hy v s).2)
  have eY : ∀ (v : GridPt G K) (a : G.Act h),
      (∑ b, I.opol k ω h s b * ∑ s', G.trans h s a b s' *
        (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s'))
      = Ytab G (I.opol k ω) ((grid G K).val v) h s a := by
    intro v a
    unfold Ytab PV
    refine Finset.sum_congr rfl (fun b _ => ?_)
    congr 1
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, G.trans_sum, one_mul]
    rfl
  simp only [eY] at this
  rw [hplay]
  exact this

end UninformedMG
end

theorem solution : type_of% @UninformedMG.chk_lemma_B_2 := @UninformedMG.chk_lemma_B_2
