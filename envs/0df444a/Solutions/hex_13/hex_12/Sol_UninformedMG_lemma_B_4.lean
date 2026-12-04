-- Prove2me | solution 1 for UninformedMG.lemma_B_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:58:15.114449+00:00
-- url     : https://prove2.me/submissions/febd6a7a-62e4-4c9c-913e-b6978bdd435b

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

/-- A product of nonnegative variables with conditional expectation at most one. -/
lemma condExp_prod_le_one {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hmono : Monotone ℱ) (hle : ∀ t, ℱ t ≤ m0)
    (X : ℕ → Ω → ℝ) (C : ℝ) (n : ℕ)
    (hX : ∀ t < n, Measurable[ℱ (t + 1)] (X t))
    (h0 : ∀ t < n, ∀ ω, 0 ≤ X t ω) (h1 : ∀ t < n, ∀ ω, X t ω ≤ C)
    (hE : ∀ t < n, P[X t | ℱ t] ≤ᵐ[P] fun _ => 1) :
    P[fun ω => ∏ t ∈ Finset.range n, X t ω | ℱ 0] ≤ᵐ[P] fun _ => 1 := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    rw [condExp_const (hle 0)]
  | succ n ih =>
    have IH := ih (fun t ht => hX t (by omega)) (fun t ht => h0 t (by omega))
      (fun t ht => h1 t (by omega)) (fun t ht => hE t (by omega))
    set Q : Ω → ℝ := fun ω => ∏ t ∈ Finset.range n, X t ω with hQ
    have hQm : Measurable[ℱ n] Q := by
      refine Finset.measurable_prod _ (fun t ht => ?_)
      rw [Finset.mem_range] at ht
      exact (hX t (by omega)).mono (hmono (by omega)) le_rfl
    have hQm0 : Measurable Q := hQm.mono (hle n) le_rfl
    have hXm0 : Measurable (X n) := (hX n (by omega)).mono (hle _) le_rfl
    have hQ0 : ∀ ω, 0 ≤ Q ω := fun ω => Finset.prod_nonneg (fun t ht => by
      rw [Finset.mem_range] at ht
      exact h0 t (by omega) ω)
    have hQC : ∀ ω, Q ω ≤ C ^ n := by
      intro ω
      have : ∏ t ∈ Finset.range n, X t ω ≤ ∏ _t ∈ Finset.range n, C :=
        Finset.prod_le_prod (fun t ht => by
          rw [Finset.mem_range] at ht
          exact h0 t (by omega) ω) (fun t ht => by
          rw [Finset.mem_range] at ht
          exact h1 t (by omega) ω)
      simpa using this
    have hQi : Integrable Q P := integrable_bdd hQm0 (C ^ n) (fun ω => by
      rw [abs_of_nonneg (hQ0 ω)]; exact hQC ω)
    have hXi : Integrable (X n) P := integrable_bdd hXm0 C (fun ω => by
      rw [abs_of_nonneg (h0 n (by omega) ω)]; exact h1 n (by omega) ω)
    have hQXi : Integrable (fun ω => Q ω * X n ω) P := by
      refine integrable_bdd (hQm0.mul hXm0) (C ^ n * C) (fun ω => ?_)
      rw [abs_of_nonneg (mul_nonneg (hQ0 ω) (h0 n (by omega) ω))]
      exact mul_le_mul (hQC ω) (h1 n (by omega) ω) (h0 n (by omega) ω)
        (le_trans (hQ0 ω) (hQC ω))
    have e : (fun ω => ∏ t ∈ Finset.range (n + 1), X t ω) = fun ω => Q ω * X n ω := by
      funext ω
      rw [Finset.prod_range_succ]
    rw [e]
    have h2 : P[fun ω => Q ω * X n ω | ℱ n] ≤ᵐ[P] Q := by
      have h3 : P[Q * X n | ℱ n] =ᵐ[P] Q * P[X n | ℱ n] :=
        condExp_mul_of_stronglyMeasurable_left hQm.stronglyMeasurable hQXi hXi
      refine h3.le.trans ?_
      filter_upwards [hE n (by omega)] with ω hω
      simp only [Pi.mul_apply]
      exact mul_le_of_le_one_right (hQ0 ω) hω
    have h4 := condExp_condExp_of_le (μ := P) (f := fun ω => Q ω * X n ω)
      (hmono (Nat.zero_le n)) (hle n)
    refine h4.symm.le.trans ?_
    exact (condExp_mono integrable_condExp hQi h2).trans IH

end General

section Step

variable {H K : ℕ} {G : Game H} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (I : Interaction G K Ω P)

lemma filt_mono {k k' : Fin K} {h h' : Fin (H + 1)} (hh : k < k' ∨ k = k' ∧ h ≤ h') :
    I.filt (toLex (k, h)) ≤ I.filt (toLex (k', h')) := by
  apply I.filt.mono
  rw [Prod.Lex.toLex_le_toLex]
  exact hh

lemma meas_opol (k : Fin K) (h : Fin H) (s : G.St h.castSucc) (b : G.Opp h) :
    Measurable[I.filt (toLex (k, 0))] (fun ω => I.opol k ω h s b) :=
  (measurable_pi_apply b).comp ((measurable_pi_apply s).comp
    ((measurable_pi_apply h).comp (I.opol_meas k)))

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

namespace Dev.B4

open MeasureTheory Dev.Prob

variable {H K : ℕ} {G : Game H}

lemma grid_bounds (hH : 0 < H) (hK : 0 < K) (n : GridPt G K) (h : Fin (H + 1)) (s : G.St h) :
    0 ≤ gridVal G K n h s ∧ gridVal G K n h s ≤ ((H:ℝ) - h.val) / H := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨by unfold gridVal; positivity, ?_⟩
  have h1 : (n h s).val ≤ K * (H - h.val) := by
    have h2 := (n h s).isLt
    have h3 : gridBound H K h ≤ K * (H - h.val) := by
      unfold gridBound
      split_ifs <;> omega
    omega
  have h4 : h.val ≤ H := Nat.lt_succ_iff.1 h.isLt
  have h5 : ((n h s).val : ℝ) ≤ (K:ℝ) * ((H:ℝ) - h.val) := by
    have : (((n h s).val : ℕ) : ℝ) ≤ ((K * (H - h.val) : ℕ) : ℝ) := by exact_mod_cast h1
    simpa [Nat.cast_sub h4] using this
  unfold gridVal
  rw [div_le_div_iff₀ (mul_pos hHr hKr) hHr]
  have := mul_le_mul_of_nonneg_right h5 hHr.le
  linarith

/-- The deterministic exponential-moment inequality of the implicit-exploration estimator. -/
lemma det {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
    (μ : α → ℝ) (ν : β → ℝ) (Pr : α → β → γ → ℝ) (c : β → γ → ℝ) (a0 : α) (η : ℝ)
    (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1) (hp : 0 < μ a0)
    (hν0 : ∀ b, 0 ≤ ν b) (hν1 : ∑ b, ν b = 1)
    (hP0 : ∀ a b s, 0 ≤ Pr a b s) (hP1 : ∀ a b, ∑ s, Pr a b s = 1)
    (hc0 : ∀ b s, 0 ≤ c b s) (hc1 : ∀ b s, c b s ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∑ a, ∑ b, ∑ s, (μ a * ν b * Pr a b s) *
        Real.exp (η * ((if a = a0 then (1:ℝ) else 0) / (μ a0 + η) * c b s
          - ∑ b', ν b' * ∑ s', Pr a0 b' s' * c b' s')) ≤ 1 := by
  set p := μ a0 with hpdef
  set Y := ∑ b', ν b' * ∑ s', Pr a0 b' s' * c b' s' with hY
  have hd : 0 < p + η := add_pos_of_pos_of_nonneg hp hη0
  have hexp : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.exp (η * u / (p + η)) ≤ 1 + η * u / p := by
    intro u hu0 hu1
    have hx : 0 ≤ η * u / p := div_nonneg (mul_nonneg hη0 hu0) hp.le
    have h1 : 0 < 1 + η * u / p := by linarith
    have h2 : η * u / (p + η) ≤ Real.log (1 + η * u / p) := by
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1)
      have e : 1 - (1 + η * u / p)⁻¹ = η * u / (p + η * u) := by
        have h3 : p + η * u ≠ 0 :=
          (add_pos_of_pos_of_nonneg hp (mul_nonneg hη0 hu0)).ne'
        have h4 : 1 + η * u / p = (p + η * u) / p := by
          rw [add_div, div_self hp.ne']
        rw [h4, inv_div]
        field_simp
        ring
      rw [e]
      refine div_le_div_of_nonneg_left (mul_nonneg hη0 hu0)
        (add_pos_of_pos_of_nonneg hp (mul_nonneg hη0 hu0)) ?_
      have := mul_le_of_le_one_right hη0 hu1
      linarith
    exact (Real.exp_le_exp.2 h2).trans_eq (Real.exp_log h1)
  have hterm : ∀ a, ∑ b, ∑ s, (μ a * ν b * Pr a b s) *
        Real.exp (η * ((if a = a0 then (1:ℝ) else 0) / (p + η) * c b s - Y))
      ≤ Real.exp (-(η * Y)) * (μ a + if a = a0 then η * Y else 0) := by
    intro a
    by_cases ha : a = a0
    · subst ha
      simp only [if_true]
      have h1 : ∀ b s, (μ a * ν b * Pr a b s) * Real.exp (η * (1 / (p + η) * c b s - Y))
          ≤ Real.exp (-(η * Y)) * (p * (ν b * Pr a b s) + η * (ν b * (Pr a b s * c b s))) := by
        intro b s
        have e : η * (1 / (p + η) * c b s - Y) = -(η * Y) + η * c b s / (p + η) := by ring
        rw [e, Real.exp_add]
        have h2 := hexp (c b s) (hc0 b s) (hc1 b s)
        have h3 : 0 ≤ μ a * ν b * Pr a b s :=
          mul_nonneg (mul_nonneg (hμ0 a) (hν0 b)) (hP0 a b s)
        have h4 := mul_le_mul_of_nonneg_left h2
          (mul_nonneg h3 (Real.exp_pos (-(η * Y))).le)
        have e2 : μ a * ν b * Pr a b s * Real.exp (-(η * Y)) * (1 + η * c b s / p)
            = Real.exp (-(η * Y)) * (p * (ν b * Pr a b s) + η * (ν b * (Pr a b s * c b s))) := by
          rw [← hpdef]
          field_simp
        rw [e2] at h4
        refine le_trans (le_of_eq (by ring)) h4
      refine le_trans (Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun s _ => h1 b s)))
        (le_of_eq ?_)
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, hP1, mul_one, hν1]
      rw [← hpdef, ← hY]
    · simp only [if_neg ha, zero_div, zero_mul, zero_sub, mul_neg, add_zero]
      refine le_of_eq ?_
      simp only [← Finset.sum_mul, ← Finset.mul_sum, hP1, mul_one, hν1]
      ring
  refine le_trans (Finset.sum_le_sum (fun a _ => hterm a)) ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hμ1, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have h1 := Real.add_one_le_exp (η * Y)
  have h2 := mul_le_mul_of_nonneg_left (show 1 + η * Y ≤ Real.exp (η * Y) by linarith)
    (Real.exp_pos (-(η * Y))).le
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2

/-- Mixed policies are averages of deterministic ones: the marginal identity. -/
lemma marginal {J : Type*} [Fintype J] [DecidableEq J] {κ : J → Type*} [∀ j, Fintype (κ j)]
    (x : (j : J) → κ j → ℝ) (hx : ∀ j, ∑ a, x j a = 1) (j0 : J) (φ : κ j0 → ℝ) :
    ∑ F : (j : J) → κ j, (∏ j, x j (F j)) * φ (F j0) = ∑ a, x j0 a * φ a := by
  set χ : (j : J) → κ j → ℝ := Function.update (fun _ _ => (1:ℝ)) j0 φ with hχ
  have h0 : χ j0 = φ := by rw [hχ, Function.update_self]
  have h1 : ∀ j, j ≠ j0 → χ j = fun _ => 1 := fun j hj => by
    rw [hχ, Function.update_of_ne hj]
  have h2 : ∀ F : (j : J) → κ j, (∏ j, x j (F j)) * φ (F j0) = ∏ j, (x j (F j) * χ j (F j)) := by
    intro F
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single j0 (fun j _ hj => by rw [h1 j hj]) (by simp), h0]
  simp only [h2]
  rw [← Fintype.prod_sum (fun j a => x j a * χ j a)]
  rw [Finset.prod_eq_single j0, h0]
  · intro j _ hj
    simp only [h1 j hj, mul_one, hx]
  · simp

end Dev.B4

open MeasureTheory Dev.B4 Dev.Prob in
theorem chk_lemma_B_4 {H K : ℕ} (hH : 2 ≤ H) (hK : 1 ≤ K) (G : Game H) (A : ℕ)
    (hA : ∀ h, Fintype.card (G.Act h) ≤ A)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (I : Interaction G K Ω P)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / (2 * (G.numStates : ℝ)))
    (R : Run (grid G K) lam I) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P {ω | ∃ (v : (grid G K).C) (x : LPolicy G), IsLPolicy G x ∧
      (Real.log (Fintype.card (grid G K).C) + (G.numStates : ℝ) * Real.log A + Real.log (2 / δ)) / lam <
        ∑ k : Fin K, ∑ h : Fin H, R.q k ω h (I.st k h.castSucc ω) v / R.w k.castSucc ω v *
          ∑ a, x h (I.st k h.castSucc ω) a *
            (Yhat (grid G K) lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) (I.traj k ω) h
                (I.st k h.castSucc ω) v a -
              Ytab G (I.opol k ω) ((grid G K).val v) h (I.st k h.castSucc ω) a)} ≤
      ENNReal.ofReal (δ / 2) := by
  have hH0 : 0 < H := by omega
  have hK0 : 0 < K := by omega
  have hHr : (0:ℝ) < H := by exact_mod_cast hH0
  have hB1 := fun ω k => lemma_B_1 hH hK G A hA I lam hlam0 hlam R ω k
  have hw0 : ∀ ω (j : Fin (K + 1)) v, 0 < R.w j ω v := fun ω j v => (hB1 ω ⟨0, hK0⟩).1 j v
  have hπ0 : ∀ ω (j : Fin (K + 1)) h s v a, 0 < R.pi j ω h s v a :=
    fun ω j => (hB1 ω ⟨0, hK0⟩).2.1 j
  have hμ0 : ∀ ω (k : Fin K) h s a,
      0 < mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a := by
    intro ω k h s a
    have hq := (R.q_feasible k ω).1 h s
    have : ∃ v, 0 < R.q k ω h s v := by
      by_contra hc
      have h0 : ∀ v, R.q k ω h s v = 0 := fun v =>
        le_antisymm (not_lt.1 (fun hv => hc ⟨v, hv⟩)) (hq.1 v)
      have := hq.2
      simp [h0] at this
    obtain ⟨v, hv⟩ := this
    exact Finset.sum_pos' (fun u _ => mul_nonneg (hq.1 u) (hπ0 _ _ _ _ _ _).le)
      ⟨v, Finset.mem_univ _, mul_pos hv (hπ0 _ _ _ _ _ _)⟩
  have hc : ∀ (v : GridPt G K) (h : Fin H) (s : G.St h.castSucc) (a : G.Act h) (b : G.Opp h)
      (s' : G.St h.succ), 0 ≤ G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s' ∧
        G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s' ≤ 1 := by
    intro v h s a b s'
    have h1 := grid_bounds hH0 hK0 v h.succ s'
    have h2 : G.loss h s a b / (H:ℝ) ≤ 1 / H :=
      div_le_div_of_nonneg_right (G.loss_le_one _ _ _ _) hHr.le
    refine ⟨add_nonneg (div_nonneg (G.loss_nonneg _ _ _ _) hHr.le) h1.1, ?_⟩
    have h3 : 1 / (H:ℝ) + ((H:ℝ) - h.succ.val) / H ≤ 1 := by
      rw [← add_div, div_le_one hHr, Fin.val_succ]
      push_cast
      have : (0:ℝ) ≤ h.val := Nat.cast_nonneg _
      linarith
    linarith [h1.2]
  have hY : ∀ (ω : Ω) (k : Fin K) (v : GridPt G K) (h : Fin H) (s : G.St h.castSucc) (a : G.Act h),
      0 ≤ Ytab G (I.opol k ω) (gridVal G K v) h s a ∧
        Ytab G (I.opol k ω) (gridVal G K v) h s a ≤ 1 := by
    intro ω k v h s a
    have hν := I.opol_valid k ω h s
    have eY : Ytab G (I.opol k ω) (gridVal G K v) h s a = ∑ b, I.opol k ω h s b *
        ∑ s', G.trans h s a b s' * (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s') := by
      unfold Ytab PV
      refine Finset.sum_congr rfl (fun b _ => ?_)
      congr 1
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, G.trans_sum, one_mul]
    rw [eY]
    have h1 : ∀ b, 0 ≤ ∑ s', G.trans h s a b s' *
          (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s') ∧
        ∑ s', G.trans h s a b s' * (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s') ≤ 1 := by
      intro b
      refine ⟨Finset.sum_nonneg (fun s' _ => mul_nonneg (G.trans_nonneg _ _ _ _ _)
        (hc v h s a b s').1), ?_⟩
      exact le_trans (Finset.sum_le_sum (fun s' _ => mul_le_of_le_one_right
        (G.trans_nonneg _ _ _ _ _) (hc v h s a b s').2)) (G.trans_sum h s a b).le
    exact ⟨Finset.sum_nonneg (fun b _ => mul_nonneg (hν.1 b) (h1 b).1),
      le_trans (Finset.sum_le_sum (fun b _ => mul_le_of_le_one_right (hν.1 b) (h1 b).2))
        hν.2.le⟩
  -- the exponent for a candidate and a deterministic policy
  set X : GridPt G K → ((h : Fin H) → G.St h.castSucc → G.Act h) → Fin K → Fin H → Ω → ℝ :=
    fun v f k h ω => lam * (R.q k ω h (I.st k h.castSucc ω) v / R.w k.castSucc ω v *
      (Yhat (grid G K) lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) (I.traj k ω) h
          (I.st k h.castSucc ω) v (f h (I.st k h.castSucc ω)) -
        Ytab G (I.opol k ω) (gridVal G K v) h (I.st k h.castSucc ω)
          (f h (I.st k h.castSucc ω)))) with hX
  have hfix : ∀ (v : GridPt G K) (f : (h : Fin H) → G.St h.castSucc → G.Act h),
      ∫ ω, (∏ k : Fin K, ∏ h : Fin H, Real.exp (X v f k h ω)) ∂P ≤ 1 ∧
      Integrable (fun ω => ∏ k : Fin K, ∏ h : Fin H, Real.exp (X v f k h ω)) P := by
    intro v f
    -- measurability
    have mw : ∀ k : Fin K, Measurable[I.filt (toLex (k, 0))] (fun ω => R.w k.castSucc ω v) :=
      fun k => (measurable_pi_apply v).comp (R.w_meas k)
    have mπ : ∀ (k : Fin K) h s u a, Measurable[I.filt (toLex (k, 0))]
        (fun ω => R.pi k.castSucc ω h s u a) := fun k h s u a =>
      (measurable_pi_apply a).comp ((measurable_pi_apply u).comp ((measurable_pi_apply s).comp
        ((measurable_pi_apply h).comp (R.pi_meas k))))
    have mq : ∀ (k : Fin K) h s (u : GridPt G K), Measurable[I.filt (toLex (k, 0))]
        (fun ω => R.q k ω h s u) := fun k h s u =>
      (measurable_pi_apply u).comp ((measurable_pi_apply s).comp
        ((measurable_pi_apply h).comp (R.q_meas k)))
    have mμ : ∀ (k : Fin K) h s a, Measurable[I.filt (toLex (k, 0))]
        (fun ω => mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a) := by
      intro k h s a
      unfold mixPol
      exact Finset.measurable_sum _ (fun u _ => (mq k h s u).mul (mπ k h s u a))
    have mY : ∀ (k : Fin K) h s a, Measurable[I.filt (toLex (k, 0))]
        (fun ω => Ytab G (I.opol k ω) (gridVal G K v) h s a) := by
      intro k h s a
      unfold Ytab
      exact Finset.measurable_sum _ (fun b _ => (meas_opol I k h s b).mul measurable_const)
    set F : (k : Fin K) → (h : Fin H) → G.St h.castSucc → G.Act h → G.Opp h → G.St h.succ → Ω → ℝ :=
      fun k h s a b s' ω => lam * (R.q k ω h s v / R.w k.castSucc ω v *
        ((if a = f h s then (1:ℝ) else 0) /
            (mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s (f h s) +
              lam * R.q k ω h s v / R.w k.castSucc ω v) *
            (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s')
          - Ytab G (I.opol k ω) (gridVal G K v) h s (f h s))) with hF
    have mF : ∀ k h s a b s', Measurable[I.filt (toLex (k, 0))] (F k h s a b s') := by
      intro k h s a b s'
      refine measurable_const.mul (((mq k h s v).div (mw k)).mul (Measurable.sub ?_ (mY k h s _)))
      exact (measurable_const.div ((mμ k h s _).add
        ((measurable_const.mul (mq k h s v)).div (mw k)))).mul measurable_const
    have eX : ∀ k h ω, X v f k h ω = F k h (I.st k h.castSucc ω) (I.act k h ω) (I.opp k h ω)
        (I.st k h.succ ω) ω := by
      intro k h ω
      have h1 : (I.traj k ω).st h.castSucc = I.st k h.castSucc ω := rfl
      have h2 : (I.traj k ω).act h = I.act k h ω := rfl
      have h3 : (I.traj k ω).st h.succ = I.st k h.succ ω := rfl
      have h4 : (I.traj k ω).loss h =
          G.loss h (I.st k h.castSucc ω) (I.act k h ω) (I.opp k h ω) := rfl
      simp only [hX, hF, Yhat, eta, h1, h2, h3, h4, true_and]
      rfl
    have hlast : ∀ (k : Fin K) (h : Fin (H + 1)),
        I.filt (toLex (k, h)) ≤ I.filt (toLex (k, Fin.last H)) :=
      fun k h => filt_mono I (Or.inr ⟨rfl, Fin.le_last _⟩)
    have mX : ∀ k h, Measurable[I.filt (toLex (k, h.succ))] (X v f k h) := by
      intro k h
      have h0 : I.filt (toLex (k, 0)) ≤ I.filt (toLex (k, h.succ)) :=
        filt_mono I (Or.inr ⟨rfl, Fin.zero_le _⟩)
      have hcs : I.filt (toLex (k, h.castSucc)) ≤ I.filt (toLex (k, h.succ)) :=
        filt_mono I (Or.inr ⟨rfl, (Fin.castSucc_lt_succ (i := h)).le⟩)
      have mtup : Measurable[I.filt (toLex (k, h.succ))] (fun ω => (I.st k h.castSucc ω,
          I.act k h ω, I.opp k h ω, I.st k h.succ ω)) :=
        ((I.st_meas k _).mono hcs le_rfl).prodMk ((I.act_meas k h).prodMk
          ((I.opp_meas k h).prodMk (I.st_meas k _)))
      have e : X v f k h = fun ω => F k h (I.st k h.castSucc ω) (I.act k h ω) (I.opp k h ω)
          (I.st k h.succ ω) ω := funext (eX k h)
      rw [e]
      exact @meas_sel Ω (I.filt (toLex (k, h.succ))) _ _ _ _ _ _ mtup
        (fun x ω => F k h x.1 x.2.1 x.2.2.1 x.2.2.2 ω)
        (fun x => (mF k h _ _ _ _).mono h0 le_rfl)
    have mXa : ∀ k h, Measurable (X v f k h) := fun k h => (mX k h).mono (I.filt.le _) le_rfl
    -- bounds
    have hXb : ∀ k h ω, X v f k h ω ≤ 1 := by
      intro k h ω
      set s := I.st k h.castSucc ω with hs
      set η := lam * R.q k ω h s v / R.w k.castSucc ω v with hη
      have hq := R.q_feasible k ω
      have hq0 : 0 ≤ R.q k ω h s v := (hq.1 h s).1 v
      have hη0 : 0 ≤ η := div_nonneg (mul_nonneg hlam0.le hq0) (hw0 _ _ _).le
      have hη1 : η ≤ 1 := (div_le_one (hw0 _ _ _)).2 (hq.2.2 h s v)
      rw [eX]
      set a := I.act k h ω
      set b := I.opp k h ω
      set s' := I.st k h.succ ω
      have e : F k h s a b s' ω = η * ((if a = f h s then (1:ℝ) else 0) /
            (mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s (f h s) + η) *
            (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s'))
          - η * Ytab G (I.opol k ω) (gridVal G K v) h s (f h s) := by
        simp only [hF, ← hη]
        rw [hη]
        ring
      rw [e]
      have h1 := mul_nonneg hη0 (hY ω k v h s (f h s)).1
      have hp := hμ0 ω k h s (f h s)
      set p := mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s (f h s)
      have hd : 0 < p + η := add_pos_of_pos_of_nonneg hp hη0
      have h2 : (if a = f h s then (1:ℝ) else 0) / (p + η) *
          (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s') ≤ 1 / (p + η) := by
        have h3 : (if a = f h s then (1:ℝ) else 0) / (p + η) ≤ 1 / (p + η) :=
          div_le_div_of_nonneg_right (by split_ifs <;> norm_num) hd.le
        have := mul_le_mul h3 (hc v h s a b s').2 (hc v h s a b s').1 (one_div_nonneg.2 hd.le)
        simpa using this
      have h4 := mul_le_mul_of_nonneg_left h2 hη0
      have h5 : η * (1 / (p + η)) ≤ 1 := by
        rw [mul_one_div, div_le_one hd]
        linarith
      linarith
    have hstep : ∀ k h, P[fun ω => Real.exp (X v f k h ω) | I.filt (toLex (k, h.castSucc))]
        ≤ᵐ[P] fun _ => 1 := by
      intro k h
      have h0 : I.filt (toLex (k, 0)) ≤ I.filt (toLex (k, h.castSucc)) :=
        filt_mono I (Or.inr ⟨rfl, Fin.zero_le _⟩)
      set g : G.Act h → G.Opp h → G.St h.succ → Ω → ℝ := fun a b s' ω =>
        Real.exp (F k h (I.st k h.castSucc ω) a b s' ω) with hg
      have mg : ∀ a b s', Measurable[I.filt (toLex (k, h.castSucc))] (g a b s') := by
        intro a b s'
        refine Real.measurable_exp.comp ?_
        exact @meas_sel Ω (I.filt (toLex (k, h.castSucc))) _ _ _ _ _ _ (I.st_meas k h.castSucc)
          (fun s ω => F k h s a b s' ω) (fun s => (mF k h s a b s').mono h0 le_rfl)
      have gb : ∀ a b s' ω, |g a b s' ω| ≤ Real.exp 1 := by
        intro a b s' ω
        simp only [hg, Real.abs_exp]
        refine Real.exp_le_exp.2 ?_
        set s := I.st k h.castSucc ω with hs
        set η := lam * R.q k ω h s v / R.w k.castSucc ω v with hη
        have hq := R.q_feasible k ω
        have hq0 : 0 ≤ R.q k ω h s v := (hq.1 h s).1 v
        have hη0 : 0 ≤ η := div_nonneg (mul_nonneg hlam0.le hq0) (hw0 _ _ _).le
        have hη1 : η ≤ 1 := (div_le_one (hw0 _ _ _)).2 (hq.2.2 h s v)
        have e : F k h s a b s' ω = η * ((if a = f h s then (1:ℝ) else 0) /
              (mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s (f h s) + η) *
              (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s'))
            - η * Ytab G (I.opol k ω) (gridVal G K v) h s (f h s) := by
          simp only [hF, ← hη]
          rw [hη]
          ring
        rw [e]
        have h1 := mul_nonneg hη0 (hY ω k v h s (f h s)).1
        have hp := hμ0 ω k h s (f h s)
        set p := mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s (f h s)
        have hd : 0 < p + η := add_pos_of_pos_of_nonneg hp hη0
        have h2 : (if a = f h s then (1:ℝ) else 0) / (p + η) *
            (G.loss h s a b / (H:ℝ) + gridVal G K v h.succ s') ≤ 1 / (p + η) := by
          have h3 : (if a = f h s then (1:ℝ) else 0) / (p + η) ≤ 1 / (p + η) :=
            div_le_div_of_nonneg_right (by split_ifs <;> norm_num) hd.le
          have := mul_le_mul h3 (hc v h s a b s').2 (hc v h s a b s').1 (one_div_nonneg.2 hd.le)
          simpa using this
        have h4 := mul_le_mul_of_nonneg_left h2 hη0
        have h5 : η * (1 / (p + η)) ≤ 1 := by
          rw [mul_one_div, div_le_one hd]
          linarith
        linarith
      have hs := step_expect I k h g mg _ gb
      have e : (fun ω => Real.exp (X v f k h ω))
          = fun ω => g (I.act k h ω) (I.opp k h ω) (I.st k h.succ ω) ω := by
        funext ω
        simp only [hg, eX]
      rw [e]
      refine hs.le.trans (Filter.Eventually.of_forall (fun ω => ?_))
      set s := I.st k h.castSucc ω with hsdef
      have hplay : I.lpol k ω h s = mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s := by
        rw [R.play k ω]
      set μ := mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s with hμ
      set η := lam * R.q k ω h s v / R.w k.castSucc ω v with hη
      have hq := R.q_feasible k ω
      have hq0 : 0 ≤ R.q k ω h s v := (hq.1 h s).1 v
      have hη0 : 0 ≤ η := div_nonneg (mul_nonneg hlam0.le hq0) (hw0 _ _ _).le
      have hη1 : η ≤ 1 := (div_le_one (hw0 _ _ _)).2 (hq.2.2 h s v)
      have hμ1 : ∑ a, μ a = 1 := by
        rw [← hplay]
        exact (I.lpol_valid k ω h s).2
      have hd := det (α := G.Act h) (β := G.Opp h) (γ := G.St h.succ) μ (I.opol k ω h s)
        (G.trans h s)
        (fun b s' => G.loss h s (f h s) b / (H:ℝ) + gridVal G K v h.succ s') (f h s) η
        (fun a => (hμ0 ω k h s a).le) hμ1 (hμ0 ω k h s _) (I.opol_valid k ω h s).1
        (I.opol_valid k ω h s).2 (G.trans_nonneg h s) (G.trans_sum h s)
        (fun b s' => (hc v h s _ b s').1) (fun b s' => (hc v h s _ b s').2) hη0 hη1
      have eY : (∑ b', I.opol k ω h s b' * ∑ s', G.trans h s (f h s) b' s' *
            (G.loss h s (f h s) b' / (H:ℝ) + gridVal G K v h.succ s'))
          = Ytab G (I.opol k ω) (gridVal G K v) h s (f h s) := by
        unfold Ytab PV
        refine Finset.sum_congr rfl (fun b _ => ?_)
        congr 1
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, G.trans_sum, one_mul]
      rw [eY] at hd
      dsimp only
      simp only [← hsdef, hplay]
      refine le_trans (le_of_eq ?_) hd
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
        Finset.sum_congr rfl (fun s' _ => ?_)))
      congr 1
      simp only [hg, hF, ← hsdef, ← hμ, ← hη]
      congr 1
      by_cases ha : a = f h s
      · rw [if_pos ha, ha]
        rw [hη]
        ring
      · rw [if_neg ha]
        rw [hη]
        ring
    -- one episode
    set W : Fin K → Ω → ℝ := fun k ω => ∏ h : Fin H, Real.exp (X v f k h ω) with hW
    have hW0 : ∀ k ω, 0 < W k ω := fun k ω => Finset.prod_pos (fun _ _ => Real.exp_pos _)
    have hWC : ∀ k ω, W k ω ≤ Real.exp 1 ^ H := by
      intro k ω
      have : W k ω ≤ ∏ _h : Fin H, Real.exp 1 :=
        Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
          (fun h _ => Real.exp_le_exp.2 (hXb k h ω))
      simpa using this
    have mW : ∀ k, Measurable[I.filt (toLex (k, Fin.last H))] (W k) := by
      intro k
      exact Finset.measurable_prod _ (fun h _ =>
        Real.measurable_exp.comp ((mX k h).mono (hlast k _) le_rfl))
    have hWE : ∀ k : Fin K, P[W k | I.filt (toLex (k, 0))] ≤ᵐ[P] fun _ => 1 := by
      intro k
      set ℱ : ℕ → MeasurableSpace Ω := fun i =>
        I.filt (toLex (k, ⟨min i H, Nat.lt_succ_of_le (min_le_right _ _)⟩)) with hℱ
      set Z : ℕ → Ω → ℝ := fun i ω => if h : i < H then Real.exp (X v f k ⟨i, h⟩ ω) else 1 with hZ
      have hmono : Monotone ℱ := fun a b hab =>
        filt_mono I (Or.inr ⟨rfl, Fin.mk_le_mk.2 (min_le_min_right _ hab)⟩)
      have hℱs : ∀ i (hi : i < H), ℱ i = I.filt (toLex (k, (⟨i, hi⟩ : Fin H).castSucc)) := by
        intro i hi
        have e : (⟨min i H, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (H + 1))
            = (⟨i, hi⟩ : Fin H).castSucc := Fin.ext (min_eq_left hi.le)
        simp only [hℱ, e]
      have hℱs' : ∀ i (hi : i < H), ℱ (i + 1) = I.filt (toLex (k, (⟨i, hi⟩ : Fin H).succ)) := by
        intro i hi
        have e : (⟨min (i + 1) H, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (H + 1))
            = (⟨i, hi⟩ : Fin H).succ := Fin.ext (min_eq_left (Nat.succ_le_of_lt hi))
        simp only [hℱ, e]
      have eZ : ∀ i (hi : i < H), Z i = fun ω => Real.exp (X v f k ⟨i, hi⟩ ω) := by
        intro i hi
        funext ω
        simp only [hZ, dif_pos hi]
      have h1 := condExp_prod_le_one (P := P) ℱ hmono (fun i => I.filt.le _) Z (Real.exp 1) H
        (fun i hi => by
          rw [eZ i hi, hℱs' i hi]
          exact Real.measurable_exp.comp (mX k _))
        (fun i hi ω => by rw [eZ i hi]; exact (Real.exp_pos _).le)
        (fun i hi ω => by rw [eZ i hi]; exact Real.exp_le_exp.2 (hXb _ _ _))
        (fun i hi => by
          rw [eZ i hi, hℱs i hi]
          exact hstep k _)
      have e0 : ℱ 0 = I.filt (toLex (k, 0)) := by
        have e : (⟨min 0 H, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (H + 1)) = 0 :=
          Fin.ext (by simp)
        simp only [hℱ, e]
      have eP : (fun ω => ∏ i ∈ Finset.range H, Z i ω) = W k := by
        funext ω
        simp only [hW]
        rw [← Fin.prod_univ_eq_prod_range (fun i => Z i ω)]
        exact Finset.prod_congr rfl (fun h _ => by simp only [hZ, dif_pos h.isLt, Fin.eta])
      rw [eP, e0] at h1
      exact h1
    -- all episodes
    set ℱ : ℕ → MeasurableSpace Ω := fun j =>
      if h : j < K then I.filt (toLex (⟨j, h⟩, 0)) else ‹MeasurableSpace Ω› with hℱ
    set Y : ℕ → Ω → ℝ := fun j ω => if h : j < K then W ⟨j, h⟩ ω else 1 with hYd
    have hℱle : ∀ j, ℱ j ≤ ‹MeasurableSpace Ω› := by
      intro j
      simp only [hℱ]
      split_ifs
      · exact I.filt.le _
      · exact le_rfl
    have hℱmono : Monotone ℱ := by
      intro a b hab
      by_cases hb : b < K
      · have ha : a < K := by omega
        simp only [hℱ, dif_pos ha, dif_pos hb]
        rcases hab.eq_or_lt with h | h
        · subst h
          exact le_rfl
        · exact filt_mono I (Or.inl h)
      · have e : ℱ b = ‹MeasurableSpace Ω› := by simp only [hℱ, dif_neg hb]
        rw [e]
        exact hℱle a
    have eY : ∀ j (hj : j < K), Y j = W ⟨j, hj⟩ := by
      intro j hj
      funext ω
      simp only [hYd, dif_pos hj]
    have hmain := condExp_prod_le_one (P := P) ℱ hℱmono hℱle Y (Real.exp 1 ^ H) K
      (fun j hj => by
        have hm : I.filt (toLex (⟨j, hj⟩, Fin.last H)) ≤ ℱ (j + 1) := by
          by_cases h : j + 1 < K
          · simp only [hℱ, dif_pos h]
            exact filt_mono I (Or.inl (Fin.mk_lt_mk.2 (Nat.lt_succ_self j)))
          · simp only [hℱ, dif_neg h]
            exact I.filt.le _
        rw [eY j hj]
        exact (mW _).mono hm le_rfl)
      (fun j hj ω => by rw [eY j hj]; exact (hW0 _ _).le)
      (fun j hj ω => by rw [eY j hj]; exact hWC _ _)
      (fun j hj => by
        have e2 : ℱ j = I.filt (toLex (⟨j, hj⟩, 0)) := by simp only [hℱ, dif_pos hj]
        rw [eY j hj, e2]
        exact hWE _)
    have hZe : (fun ω => ∏ j ∈ Finset.range K, Y j ω) = fun ω => ∏ k : Fin K, W k ω := by
      funext ω
      rw [← Fin.prod_univ_eq_prod_range (fun j => Y j ω)]
      exact Finset.prod_congr rfl (fun k _ => by simp only [hYd, dif_pos k.isLt, Fin.eta])
    rw [hZe] at hmain
    have hZi : Integrable (fun ω => ∏ k : Fin K, W k ω) P := by
      refine integrable_bdd (Finset.measurable_prod _ (fun k _ =>
        (mW k).mono (I.filt.le _) le_rfl)) (∏ _k : Fin K, Real.exp 1 ^ H) (fun ω => ?_)
      rw [abs_of_pos (Finset.prod_pos (fun k _ => hW0 k ω))]
      exact Finset.prod_le_prod (fun k _ => (hW0 k ω).le) (fun k _ => hWC k ω)
    refine ⟨?_, hZi⟩
    change ∫ ω, (∏ k : Fin K, W k ω) ∂P ≤ 1
    rw [← integral_condExp (hℱle 0) (f := fun ω => ∏ k : Fin K, W k ω)]
    refine le_trans (integral_mono_ae integrable_condExp (integrable_const 1) hmain) ?_
    simp
  -- Markov for each pair, then the union bound
  set N : ℕ := Fintype.card (GridPt G K) with hN
  have hNc : Fintype.card (grid G K).C = N := rfl
  have hN0 : (0:ℝ) < N := by
    have : Nonempty (GridPt G K) := (inferInstance : Nonempty (grid G K).C)
    exact_mod_cast (Fintype.card_pos (α := GridPt G K))
  have hA1 : 1 ≤ A := le_trans (Fintype.card_pos (α := G.Act ⟨0, hH0⟩)) (hA _)
  have hAr : (0:ℝ) < A := by exact_mod_cast hA1
  set T : ℝ := Real.log N + (G.numStates : ℝ) * Real.log A + Real.log (2 / δ) with hT
  have hexpT : Real.exp T = N * (A:ℝ) ^ G.numStates * (2 / δ) := by
    rw [hT, Real.exp_add, Real.exp_add, Real.exp_log hN0, Real.exp_nat_mul, Real.exp_log hAr,
      Real.exp_log (div_pos two_pos hδ0)]
  set E : GridPt G K × ((j : Σ h : Fin H, G.St h.castSucc) → G.Act j.1) → Set Ω := fun p =>
    {ω | Real.exp T ≤ ∏ k : Fin K, ∏ h : Fin H,
      Real.exp (X p.1 (fun h s => p.2 ⟨h, s⟩) k h ω)} with hE
  have hEb : ∀ p, P (E p) ≤ ENNReal.ofReal (1 / Real.exp T) := by
    intro p
    obtain ⟨h1, h2⟩ := hfix p.1 (fun h s => p.2 ⟨h, s⟩)
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (Filter.Eventually.of_forall (fun ω => Finset.prod_nonneg (fun k _ =>
        Finset.prod_nonneg (fun h _ => (Real.exp_pos
          (X p.1 (fun h s => p.2 ⟨h, s⟩) k h ω)).le)))) h2 (Real.exp T)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact le_trans hm h1
  have hcount : Fintype.card ((j : Σ h : Fin H, G.St h.castSucc) → G.Act j.1)
      ≤ A ^ G.numStates := by
    rw [Fintype.card_pi]
    refine le_trans (Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun (j : Σ h : Fin H, G.St h.castSucc) _ => hA j.1)) (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_sigma]
    rfl
  have hunion : P (⋃ p, E p) ≤ ENNReal.ofReal (δ / 2) := by
    refine le_trans (measure_iUnion_fintype_le _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun p _ => hEb p)) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, ← hN,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_one_div, div_le_iff₀ (Real.exp_pos _), hexpT]
    have h1 : ((N * Fintype.card ((j : Σ h : Fin H, G.St h.castSucc) → G.Act j.1) : ℕ) : ℝ)
        ≤ N * (A:ℝ) ^ G.numStates := by
      exact_mod_cast Nat.mul_le_mul_left N hcount
    have e : δ / 2 * (N * (A:ℝ) ^ G.numStates * (2 / δ)) = N * (A:ℝ) ^ G.numStates := by
      field_simp
    rw [e]
    exact h1
  refine le_trans (measure_mono ?_) hunion
  rintro ω ⟨v, x, hx, hlt⟩
  change GridPt G K at v
  by_contra hnot
  rw [Set.mem_iUnion, not_exists] at hnot
  rw [hNc, ← hT] at hlt
  refine absurd hlt (not_lt.2 ?_)
  -- every deterministic policy satisfies the bound
  have hdet : ∀ F : (j : Σ h : Fin H, G.St h.castSucc) → G.Act j.1,
      ∑ k : Fin K, ∑ h : Fin H, X v (fun h s => F ⟨h, s⟩) k h ω ≤ T := by
    intro F
    have h1 := hnot (v, F)
    simp only [hE, Set.mem_setOf_eq, not_le] at h1
    have h2 : ∏ k : Fin K, ∏ h : Fin H, Real.exp (X v (fun h s => F ⟨h, s⟩) k h ω)
        = Real.exp (∑ k : Fin K, ∑ h : Fin H, X v (fun h s => F ⟨h, s⟩) k h ω) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl (fun k _ => (Real.exp_sum _ _).symm)
    rw [h2, Real.exp_lt_exp] at h1
    exact h1.le
  set c : Fin K → Fin H → ℝ := fun k h =>
    R.q k ω h (I.st k h.castSucc ω) v / R.w k.castSucc ω v with hcdef
  set D : (k : Fin K) → (h : Fin H) → G.Act h → ℝ := fun k h a =>
    Yhat (grid G K) lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) (I.traj k ω) h
        (I.st k h.castSucc ω) v a -
      Ytab G (I.opol k ω) (gridVal G K v) h (I.st k h.castSucc ω) a with hD
  set xx : (j : Σ h : Fin H, G.St h.castSucc) → G.Act j.1 → ℝ := fun j a => x j.1 j.2 a with hxx
  have hxx1 : ∀ j, ∑ a, xx j a = 1 := fun j => (hx j.1 j.2).2
  have hPx1 : ∑ F : (j : Σ h : Fin H, G.St h.castSucc) → G.Act j.1, ∏ j, xx j (F j) = 1 := by
    rw [← Fintype.prod_sum xx]
    exact Finset.prod_eq_one (fun j _ => hxx1 j)
  have havg : ∑ F : (j : Σ h : Fin H, G.St h.castSucc) → G.Act j.1,
        (∏ j, xx j (F j)) * ∑ k : Fin K, ∑ h : Fin H, X v (fun h s => F ⟨h, s⟩) k h ω
      = lam * ∑ k : Fin K, ∑ h : Fin H, c k h *
          ∑ a, x h (I.st k h.castSucc ω) a * D k h a := by
    have e : ∀ (F : (j : Σ h : Fin H, G.St h.castSucc) → G.Act j.1) (k : Fin K) (h : Fin H),
        X v (fun h s => F ⟨h, s⟩) k h ω = lam * c k h * D k h (F ⟨h, I.st k h.castSucc ω⟩) := by
      intro F k h
      simp only [hX, hcdef, hD]
      ring
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    have hm := marginal xx hxx1 ⟨h, I.st k h.castSucc ω⟩ (D k h)
    have e2 : ∑ F : (j : Σ h : Fin H, G.St h.castSucc) → G.Act j.1,
          (∏ j, xx j (F j)) * (lam * c k h * D k h (F ⟨h, I.st k h.castSucc ω⟩))
        = lam * c k h * ∑ F : (j : Σ h : Fin H, G.St h.castSucc) → G.Act j.1,
          (∏ j, xx j (F j)) * D k h (F ⟨h, I.st k h.castSucc ω⟩) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun F _ => by ring)
    rw [e2, hm, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by simp only [hxx]; ring)
  have hfin : lam * ∑ k : Fin K, ∑ h : Fin H, c k h *
      ∑ a, x h (I.st k h.castSucc ω) a * D k h a ≤ T := by
    rw [← havg]
    have hnn : ∀ F : (j : Σ h : Fin H, G.St h.castSucc) → G.Act j.1, 0 ≤ ∏ j, xx j (F j) :=
      fun F => Finset.prod_nonneg (fun j _ => (hx j.1 j.2).1 _)
    refine le_trans (Finset.sum_le_sum (fun F _ => mul_le_mul_of_nonneg_left (hdet F) (hnn F))) ?_
    rw [← Finset.sum_mul, hPx1, one_mul]
  change ∑ k : Fin K, ∑ h : Fin H, c k h * ∑ a, x h (I.st k h.castSucc ω) a * D k h a ≤ T / lam
  rw [le_div_iff₀ hlam0, mul_comm]
  exact hfin

end UninformedMG
end

theorem solution : type_of% @UninformedMG.chk_lemma_B_4 := @UninformedMG.chk_lemma_B_4
