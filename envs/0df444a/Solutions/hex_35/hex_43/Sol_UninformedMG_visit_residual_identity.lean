-- Prove2me | solution 1 for UninformedMG.visit_residual_identity
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:37:54.999842+00:00
-- url     : https://prove2.me/submissions/747fb008-5e8b-41ff-8390-dc9ad0af1410

import Mathlib
import Definitions.hex_d2.hex_d7.Def_UninformedMG_grid
import Definitions.hex_9b.hex_7b.Def_UninformedMG_Run
import Definitions.hex_cb.hex_09.Def_UninformedMG_potQ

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

lemma integrable_bdd {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall (fun ω => by
    rw [Real.norm_eq_abs]; exact h ω))

end General

section Step

variable {H K : ℕ} {G : Game H} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (I : Interaction G K Ω P)

lemma filt_le (t : Fin K ×ₗ Fin (H + 1)) : I.filt t ≤ ‹MeasurableSpace Ω› := I.filt.le t

lemma filt_mono {k k' : Fin K} {h h' : Fin (H + 1)} (hh : k < k' ∨ k = k' ∧ h ≤ h') :
    I.filt (toLex (k, h)) ≤ I.filt (toLex (k', h')) := by
  apply I.filt.mono
  rw [Prod.Lex.toLex_le_toLex]
  exact hh

lemma meas_lpol (k : Fin K) (h : Fin H) (s : G.St h.castSucc) (a : G.Act h) :
    Measurable[I.filt (toLex (k, 0))] (fun ω => I.lpol k ω h s a) :=
  (measurable_pi_apply a).comp ((measurable_pi_apply s).comp
    ((measurable_pi_apply h).comp (I.lpol_meas k)))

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

namespace Dev.Visit

open MeasureTheory Dev.Prob

variable {H : ℕ} {G : Game H} {V : CandClass G}

lemma visit_zero (π : CPolicy V) (q : Mixing V) (T : Kernel G) (s₁ s : G.St 0) :
    visit V π q T s₁ 0 s = if s = s₁ then 1 else 0 := rfl

lemma visit_succ (π : CPolicy V) (q : Mixing V) (T : Kernel G) (s₁ : G.St 0) (i : Fin H)
    (s' : G.St i.succ) : visit V π q T s₁ i.succ s' =
      ∑ s, ∑ v, ∑ a, visit V π q T s₁ i.castSucc s * q i s v * π i s v a * T i s a s' := rfl

lemma visit_succ' (π : CPolicy V) (q : Mixing V) (T : Kernel G) (s₁ : G.St 0) (i : Fin H)
    (s' : G.St i.succ) : visit V π q T s₁ i.succ s' =
      ∑ s, visit V π q T s₁ i.castSucc s * ∑ a, mixPol V q π i s a * T i s a s' := by
  rw [visit_succ]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold mixPol
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun v _ => by ring)

lemma effKernel_isKernel (ν : OPolicy G) (hν : IsOPolicy G ν) : IsKernel G (effKernel G ν) := by
  intro h s a
  refine ⟨fun s' => Finset.sum_nonneg (fun b _ => mul_nonneg ((hν h s).1 b)
    (G.trans_nonneg _ _ _ _ _)), ?_⟩
  unfold effKernel
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, G.trans_sum, mul_one]
  exact (hν h s).2

lemma value_last (μ : LPolicy G) (ν : OPolicy G) (s : G.St (Fin.last H)) :
    value G μ ν (Fin.last H) s = 0 := by
  unfold value
  rw [Fin.reverseInduction_last]

lemma value_castSucc (μ : LPolicy G) (ν : OPolicy G) (i : Fin H) (s : G.St i.castSucc) :
    value G μ ν i.castSucc s = stageVal G i (μ i s) (ν i s) (value G μ ν i.succ) s := by
  conv_lhs => unfold value
  rw [Fin.reverseInduction_castSucc]
  rfl

/-- Expected one-step loss at a state. -/
noncomputable def stepLoss (μ : LPolicy G) (ν : OPolicy G) (h : Fin H) (s : G.St h.castSucc) : ℝ :=
  ∑ a, μ h s a * ∑ b, ν h s b * G.loss h s a b

lemma value_eq_sum (π : CPolicy V) (q : Mixing V) (ν : OPolicy G) (s₁ : G.St 0) :
    value G (mixPol V q π) ν 0 s₁ = ∑ h : Fin H, ∑ s,
      visit V π q (effKernel G ν) s₁ h.castSucc s * stepLoss (mixPol V q π) ν h s := by
  set μ := mixPol V q π with hμ
  set d := visit V π q (effKernel G ν) s₁ with hd
  set E : Fin (H + 1) → ℝ := fun h => ∑ s, d h s * value G μ ν h s with hE
  have hstep : ∀ i : Fin H, E i.castSucc =
      (∑ s, d i.castSucc s * stepLoss μ ν i s) + E i.succ := by
    intro i
    have e1 : E i.succ = ∑ s, d i.castSucc s *
        ∑ a, μ i s a * ∑ s', effKernel G ν i s a s' * value G μ ν i.succ s' := by
      have e0 : ∀ s', d i.succ s' = ∑ s, d i.castSucc s * ∑ a, μ i s a * effKernel G ν i s a s' :=
        fun s' => visit_succ' π q (effKernel G ν) s₁ i s'
      simp only [hE, e0, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun s' _ => by ring))
    rw [e1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← mul_add, value_castSucc]
    congr 1
    unfold stageVal stepLoss
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h1 : ∑ s', effKernel G ν i s a s' * value G μ ν i.succ s'
        = ∑ b, ν i s b * PV G i (value G μ ν i.succ) s a b := by
      unfold effKernel PV
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun s' _ => by ring))
    rw [h1, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  have htel : (∑ i : Fin H, E i.castSucc) + E (Fin.last H) = E 0 + ∑ i : Fin H, E i.succ := by
    rw [← Fin.sum_univ_castSucc, ← Fin.sum_univ_succ]
  have hElast : E (Fin.last H) = 0 := by
    simp only [hE, value_last, mul_zero, Finset.sum_const_zero]
  have hE0 : E 0 = value G μ ν 0 s₁ := by
    have : ∀ s, d 0 s = if s = s₁ then (1:ℝ) else 0 := fun s => visit_zero π q _ s₁ s
    simp only [hE, this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_add_distrib, hElast, hE0] at htel
  linarith

lemma residual_identity (π : CPolicy V) (hπ : ∀ h s v, π h s v ∈ stdSimplex ℝ (G.Act h))
    (q : Mixing V) (ν : OPolicy G) (s₁ : G.St 0) :
    ∑ h : Fin H, ∑ s, visit V π q (effKernel G ν) s₁ h.castSucc s *
        ∑ v, q h s v * (∑ a, π h s v a * Ytab G ν (V.val v) h s a - V.val v h.castSucc s) =
      value G (mixPol V q π) ν 0 s₁ / (H : ℝ) - drift V π q (effKernel G ν) s₁ := by
  rw [value_eq_sum, Finset.sum_div]
  unfold drift
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have hY : ∀ (v : V.C) (a : G.Act h), Ytab G ν (V.val v) h s a =
      (∑ b, ν h s b * G.loss h s a b) / (H : ℝ) +
        ∑ s', effKernel G ν h s a s' * V.val v h.succ s' := by
    intro v a
    unfold Ytab effKernel PV
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun b _ => by ring)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun s' _ => by ring))
  set d := visit V π q (effKernel G ν) s₁ h.castSucc s with hd
  have e1 : ∑ v, q h s v * (∑ a, π h s v a * Ytab G ν (V.val v) h s a - V.val v h.castSucc s)
      = stepLoss (mixPol V q π) ν h s / (H : ℝ) -
        ∑ v, ∑ a, q h s v * π h s v a *
          (V.val v h.castSucc s - ∑ s', effKernel G ν h s a s' * V.val v h.succ s') := by
    have h1 : stepLoss (mixPol V q π) ν h s / (H : ℝ) = ∑ v, ∑ a, q h s v * π h s v a *
        ((∑ b, ν h s b * G.loss h s a b) / (H : ℝ)) := by
      unfold stepLoss mixPol
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have h2 : V.val v h.castSucc s = ∑ a, π h s v a * V.val v h.castSucc s := by
      rw [← Finset.sum_mul, (hπ h s v).2, one_mul]
    conv_lhs => arg 2; arg 2; rw [h2]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hY]
    ring
  rw [e1, mul_sub, mul_div_assoc]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun a _ => by ring))

end Dev.Visit

open MeasureTheory Dev.Visit Dev.Prob Dev.Common in
theorem chk_visit_residual_identity {H K : ℕ} (hH : 2 ≤ H) (hK : 1 ≤ K) (G : Game H) (A : ℕ)
    (hA : ∀ h, Fintype.card (G.Act h) ≤ A)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (I : Interaction G K Ω P)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / (2 * (G.numStates : ℝ)))
    (R : Run (grid G K) lam I) (k : Fin K) :
    (∀ ω, IsKernel G (effKernel G (I.opol k ω))) ∧
    (∀ (h : Fin (H + 1)) (s : G.St h),
      P[{ω | I.st k h ω = s}.indicator (fun _ => (1 : ℝ)) | I.filt (toLex (k, 0))] =ᵐ[P]
        fun ω => visit (grid G K) (R.pi k.castSucc ω) (R.q k ω) (effKernel G (I.opol k ω))
          (I.st k 0 ω) h s) ∧
    (∀ᵐ ω ∂P,
      ∑ h : Fin H, ∑ s, (P[{ω' | I.st k h.castSucc ω' = s}.indicator (fun _ => (1 : ℝ))
          | I.filt (toLex (k, 0))]) ω *
        ∑ v, R.q k ω h s v * (∑ a, R.pi k.castSucc ω h s v a *
            Ytab G (I.opol k ω) ((grid G K).val v) h s a - (grid G K).val v h.castSucc s) =
      value G (I.lpol k ω) (I.opol k ω) 0 (I.st k 0 ω) / (H : ℝ) -
        drift (grid G K) (R.pi k.castSucc ω) (R.q k ω) (effKernel G (I.opol k ω)) (I.st k 0 ω)) ∧
    (∀ᵐ ω ∂P,
      ∑ h : Fin H, ∑ s, (P[{ω' | I.st k h.castSucc ω' = s}.indicator (fun _ => (1 : ℝ))
          | I.filt (toLex (k, 0))]) ω *
        Jbar (grid G K) (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) h s =
      Jcost (grid G K) (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) (effKernel G (I.opol k ω))
        (I.st k 0 ω)) := by
  have hker : ∀ ω, IsKernel G (effKernel G (I.opol k ω)) :=
    fun ω => effKernel_isKernel _ (I.opol_valid k ω)
  have hvis : ∀ (h : Fin (H + 1)) (s : G.St h),
      P[{ω | I.st k h ω = s}.indicator (fun _ => (1 : ℝ)) | I.filt (toLex (k, 0))] =ᵐ[P]
        fun ω => visit (grid G K) (R.pi k.castSucc ω) (R.q k ω) (effKernel G (I.opol k ω))
          (I.st k 0 ω) h s := by
    intro h
    induction h using Fin.induction with
    | zero =>
      intro s
      have hm : MeasurableSet[I.filt (toLex (k, 0))] {ω | I.st k 0 ω = s} :=
        I.st_meas k 0 (measurableSet_singleton s)
      have e : P[{ω | I.st k 0 ω = s}.indicator (fun _ => (1 : ℝ)) | I.filt (toLex (k, 0))]
          = {ω | I.st k 0 ω = s}.indicator (fun _ => (1 : ℝ)) :=
        condExp_of_stronglyMeasurable (filt_le I _) (stronglyMeasurable_const.indicator hm)
          ((integrable_const (1:ℝ)).indicator (filt_le I _ _ hm))
      rw [e]
      refine Filter.Eventually.of_forall (fun ω => ?_)
      simp only [visit_zero, Set.indicator_apply, Set.mem_setOf_eq, eq_comm]
    | succ i ih =>
      intro s'
      have hle : I.filt (toLex (k, 0)) ≤ I.filt (toLex (k, i.castSucc)) :=
        filt_mono I (Or.inr ⟨rfl, Fin.zero_le _⟩)
      set c : G.St i.castSucc → Ω → ℝ := fun s ω =>
        ∑ a, I.lpol k ω i s a * effKernel G (I.opol k ω) i s a s' with hc
      have hcm : ∀ s, Measurable[I.filt (toLex (k, 0))] (c s) := by
        intro s
        refine Finset.measurable_sum _ (fun a _ => (meas_lpol I k i s a).mul ?_)
        unfold effKernel
        exact Finset.measurable_sum _ (fun b _ => (meas_opol I k i s b).mul measurable_const)
      have hcb : ∀ s ω, 0 ≤ c s ω ∧ c s ω ≤ 1 := by
        intro s ω
        have hT := hker ω i s
        have hL := I.lpol_valid k ω i s
        refine ⟨Finset.sum_nonneg (fun a _ => mul_nonneg (hL.1 a) ((hT a).1 s')), ?_⟩
        refine le_trans (Finset.sum_le_sum (fun a _ => mul_le_of_le_one_right (hL.1 a) ?_))
          hL.2.le
        exact le_trans (Finset.single_le_sum (fun x _ => (hT a).1 x) (Finset.mem_univ s'))
          (hT a).2.le
      -- the one-step law
      have h1 : P[{ω | I.st k i.succ ω = s'}.indicator (fun _ => (1 : ℝ))
            | I.filt (toLex (k, i.castSucc))] =ᵐ[P]
          fun ω => c (I.st k i.castSucc ω) ω := by
        have := step_expect I k i (fun _ _ x _ => if x = s' then (1:ℝ) else 0)
          (fun _ _ _ => measurable_const) 1 (fun _ _ x _ => by
            by_cases h : x = s' <;> simp [h])
        have e : (fun ω => if I.st k i.succ ω = s' then (1:ℝ) else 0)
            = {ω | I.st k i.succ ω = s'}.indicator (fun _ => (1 : ℝ)) := by
          funext ω
          simp only [Set.indicator_apply, Set.mem_setOf_eq]
        rw [e] at this
        refine this.trans (Filter.Eventually.of_forall (fun ω => ?_))
        simp only [hc, effKernel, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          if_true]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => by ring)
      set χ : G.St i.castSucc → Ω → ℝ := fun s =>
        {ω | I.st k i.castSucc ω = s}.indicator (fun _ => (1 : ℝ)) with hχ
      have hsm : ∀ s, MeasurableSet {ω | I.st k i.castSucc ω = s} := fun s =>
        filt_le I _ _ (I.st_meas k i.castSucc (measurableSet_singleton s))
      have hχi : ∀ s, Integrable (χ s) P := fun s => (integrable_const (1:ℝ)).indicator (hsm s)
      have hcχi : ∀ s, Integrable (c s * χ s) P := by
        intro s
        refine integrable_bdd (((hcm s).mono (filt_le I _) le_rfl).mul
          (measurable_const.indicator (hsm s))) 1 (fun ω => ?_)
        rw [Pi.mul_apply, abs_mul, abs_of_nonneg (hcb s ω).1]
        have : |χ s ω| ≤ 1 := by
          simp only [hχ, Set.indicator_apply]
          split_ifs <;> simp
        exact mul_le_one₀ (hcb s ω).2 (abs_nonneg _) this
      have e2 : (fun ω => c (I.st k i.castSucc ω) ω) = ∑ s, c s * χ s := by
        funext ω
        rw [Finset.sum_apply, Finset.sum_eq_single (I.st k i.castSucc ω)]
        · have : ω ∈ {ω' | I.st k i.castSucc ω' = I.st k i.castSucc ω} := rfl
          simp [hχ, Set.indicator_of_mem this]
        · intro s _ hs
          have : ω ∉ {ω' | I.st k i.castSucc ω' = s} := fun h => hs h.symm
          simp [hχ, Set.indicator_of_notMem this]
        · simp
      have h2 := condExp_condExp_of_le (μ := P)
        (f := {ω | I.st k i.succ ω = s'}.indicator (fun _ => (1 : ℝ))) hle (filt_le I _)
      have h3 : P[fun ω => c (I.st k i.castSucc ω) ω | I.filt (toLex (k, 0))] =ᵐ[P]
          fun ω => ∑ s, c s ω * visit (grid G K) (R.pi k.castSucc ω) (R.q k ω)
            (effKernel G (I.opol k ω)) (I.st k 0 ω) i.castSucc s := by
        rw [e2]
        refine (condExp_finsetSum (fun s _ => hcχi s) _).trans ?_
        have : ∀ᵐ ω ∂P, ∀ s, (P[c s * χ s | I.filt (toLex (k, 0))]) ω =
            c s ω * visit (grid G K) (R.pi k.castSucc ω) (R.q k ω)
              (effKernel G (I.opol k ω)) (I.st k 0 ω) i.castSucc s := by
          refine ae_all_iff.2 (fun s => ?_)
          have h4 : P[c s * χ s | I.filt (toLex (k, 0))] =ᵐ[P] c s * P[χ s | I.filt (toLex (k, 0))] :=
            condExp_mul_of_stronglyMeasurable_left (hcm s).stronglyMeasurable (hcχi s) (hχi s)
          filter_upwards [h4, ih s] with ω h4 h5
          rw [h4, Pi.mul_apply]
          congr 1
        filter_upwards [this] with ω hω
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl (fun s _ => hω s)
      refine h2.symm.trans ((condExp_congr_ae h1).trans (h3.trans
        (Filter.Eventually.of_forall (fun ω => ?_))))
      simp only [visit_succ' (G := G)]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [mul_comm]
      simp only [hc, R.play k ω]
  have hvall : ∀ᵐ ω ∂P, ∀ (h : Fin H) (s : G.St h.castSucc),
      (P[{ω' | I.st k h.castSucc ω' = s}.indicator (fun _ => (1 : ℝ))
          | I.filt (toLex (k, 0))]) ω =
        visit (grid G K) (R.pi k.castSucc ω) (R.q k ω) (effKernel G (I.opol k ω))
          (I.st k 0 ω) h.castSucc s :=
    ae_all_iff.2 (fun h => ae_all_iff.2 (fun s => hvis h.castSucc s))
  refine ⟨hker, hvis, ?_, ?_⟩
  · filter_upwards [hvall] with ω hω
    simp only [hω]
    rw [R.play k ω]
    exact residual_identity _ (fun h s v => (run_joint R k.castSucc ω).2 h s v) _ _ _
  · filter_upwards [hvall] with ω hω
    simp only [hω]
    rfl

end UninformedMG
end

theorem solution : type_of% @UninformedMG.chk_visit_residual_identity := @UninformedMG.chk_visit_residual_identity
