-- Prove2me | solution 1 for Roberts1997.RWM.chain_stays_in_Fn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:12:47.938644+00:00
-- url     : https://prove2.me/submissions/670f58b3-b9bd-4c1c-bf9a-e5b1ff8ec795

import Definitions.hex_f0.hex_28.Def_Roberts1997_RWM_IsRegularTarget
import Definitions.hex_1d.hex_a5.Def_Roberts1997_RWM_Chain
import Definitions.hex_0d.hex_8f.Def_Roberts1997_RWM_ProofObjects

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Roberts1997.RWM.I

noncomputable def step (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (x : Fin n → ℝ)
    (e : (Fin n → ℝ) × unitInterval) : Fin n → ℝ :=
  if ((e.2 : ℝ)) < accept f n x (x + Real.sqrt (sigmaSq n l) • e.1)
  then x + Real.sqrt (sigmaSq n l) • e.1 else x

noncomputable def fLaw (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (f y))

noncomputable def logD (f : ℝ → ℝ) (y : ℝ) : ℝ := deriv f y / f y

noncomputable def logD2 (f : ℝ → ℝ) (y : ℝ) : ℝ := deriv (logD f) y

def rest (n : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val ≠ 0)

end Roberts1997.RWM.I


namespace Roberts1997.RWM.I

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

theorem A_f_cont (hf : IsRegularTarget f) : Continuous f := hf.contDiff.continuous

theorem A_f_meas (hf : IsRegularTarget f) : Measurable f := (A_f_cont hf).measurable

theorem A_targetDens_meas (hf : IsRegularTarget f) (n : ℕ) : Measurable (targetDens f n) := by
  unfold targetDens
  exact Finset.measurable_prod _ fun i _ => (A_f_meas hf).comp (measurable_pi_apply i)

theorem A_targetDens_pos (hf : IsRegularTarget f) (n : ℕ) (x : Fin n → ℝ) :
    0 < targetDens f n x :=
  Finset.prod_pos fun _ _ => hf.pos _

theorem A_accept_meas (hf : IsRegularTarget f) (n : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => accept f n p.1 p.2) := by
  unfold accept
  exact measurable_const.min (((A_targetDens_meas hf n).comp measurable_snd).div
    ((A_targetDens_meas hf n).comp measurable_fst))

theorem A_accept_nonneg (hf : IsRegularTarget f) (n : ℕ) (x y : Fin n → ℝ) :
    0 ≤ accept f n x y :=
  le_min zero_le_one (div_nonneg (A_targetDens_pos hf n y).le (A_targetDens_pos hf n x).le)

theorem A_accept_le_one (n : ℕ) (x y : Fin n → ℝ) : accept f n x y ≤ 1 := min_le_left _ _

theorem A_first_meas (n : ℕ) : Measurable (fun x : Fin n → ℝ => first x) := by
  unfold first
  by_cases h : 0 < n
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const

theorem A_first_add (n : ℕ) (x y : Fin n → ℝ) : first (x + y) = first x + first y := by
  unfold first; split_ifs <;> simp

theorem A_first_smul (n : ℕ) (c : ℝ) (x : Fin n → ℝ) : first (c • x) = c * first x := by
  unfold first; split_ifs <;> simp

theorem A_step_meas (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × ((Fin n → ℝ) × unitInterval) => step f n l p.1 p.2) := by
  unfold step
  have hy : Measurable (fun p : (Fin n → ℝ) × ((Fin n → ℝ) × unitInterval) =>
      p.1 + Real.sqrt (sigmaSq n l) • p.2.1) := by fun_prop
  refine Measurable.ite ?_ hy measurable_fst
  exact measurableSet_lt (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))
    ((A_accept_meas hf n).comp (measurable_fst.prodMk hy))

theorem A_chain_succ (n : ℕ) (l : ℝ) (m : ℕ) (ω : Omega n) :
    chain f n l (m + 1) ω = step f n l (chain f n l m ω) (ω.2 m) := rfl

theorem A_chain_meas (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (m : ℕ) :
    Measurable (chain f n l m) := by
  induction m with
  | zero => exact measurable_fst
  | succ m ih =>
    have : chain f n l (m + 1) = fun ω => step f n l (chain f n l m ω) (ω.2 m) := rfl
    rw [this]
    exact (A_step_meas hf n l).comp (ih.prodMk ((measurable_pi_apply m).comp measurable_snd))

theorem A_step_incr (n : ℕ) (l : ℝ) (x : Fin n → ℝ) (e : (Fin n → ℝ) × unitInterval) :
    first (step f n l x e) - first x =
      if ((e.2 : ℝ)) < accept f n x (x + Real.sqrt (sigmaSq n l) • e.1)
      then Real.sqrt (sigmaSq n l) * first e.1 else 0 := by
  unfold step; split_ifs <;> simp [A_first_add, A_first_smul]

theorem A_step_incr_abs (n : ℕ) (l : ℝ) (x : Fin n → ℝ) (e : (Fin n → ℝ) × unitInterval) :
    |first (step f n l x e) - first x| ≤ Real.sqrt (sigmaSq n l) * |first e.1| := by
  rw [A_step_incr]; split_ifs
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp only [abs_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)

instance A_innov_prob (n : ℕ) : IsProbabilityMeasure (innovLaw n) := by
  unfold innovLaw; infer_instance

theorem A_target_prob (hf : IsRegularTarget f) (n : ℕ) : IsProbabilityMeasure (target f n) := by
  unfold target
  have : ∀ _ : Fin n, IsProbabilityMeasure
      (volume.withDensity (fun y => ENNReal.ofReal (f y))) := by
    intro _
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal]
    · rw [hf.integral_eq_one, ENNReal.ofReal_one]
    · by_contra h
      have := integral_undef h
      rw [hf.integral_eq_one] at this
      exact one_ne_zero this
    · exact Filter.Eventually.of_forall fun y => (hf.pos y).le
  infer_instance

theorem A_f_integrable (hf : IsRegularTarget f) : Integrable f := by
  by_contra h
  have := integral_undef h
  rw [hf.integral_eq_one] at this
  exact one_ne_zero this

theorem A_chainLaw_prob (hf : IsRegularTarget f) (n : ℕ) :
    IsProbabilityMeasure (chainLaw f n) := by
  unfold chainLaw
  have := A_target_prob hf n
  infer_instance

theorem A_first_innov_memLp (n : ℕ) (p : ℝ≥0) :
    MemLp (fun e : (Fin n → ℝ) × unitInterval => first e.1) p (innovLaw n) := by
  by_cases h : 0 < n
  · have hfst : (fun e : (Fin n → ℝ) × unitInterval => first e.1) =
        (fun ξ : Fin n → ℝ => ξ ⟨0, h⟩) ∘ Prod.fst := by
      funext e; simp [first, h]
    rw [hfst]
    unfold innovLaw
    have h1 : MemLp (fun ξ : Fin n → ℝ => ξ ⟨0, h⟩) p
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      have hmp := measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) ⟨0, h⟩
      have := (memLp_id_gaussianReal (μ := 0) (v := 1) p)
      rw [← hmp.map_eq] at this
      exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply _).aemeasurable).1 this
    exact h1.comp_measurePreserving (measurePreserving_fst)
  · have : (fun e : (Fin n → ℝ) × unitInterval => first e.1) = fun _ => 0 := by
      funext e; simp [first, h]
    rw [this]; exact memLp_const 0

end Roberts1997.RWM.I


namespace Roberts1997.RWM.I

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

abbrev Inn (n : ℕ) : Type := (Fin n → ℝ) × unitInterval

noncomputable def truncS {n : ℕ} (m : ℕ) (s : ℕ → Inn n) : ℕ → Inn n :=
  fun j => if j < m then s j else (0, 0)

noncomputable def trunc {n : ℕ} (m : ℕ) (ω : Omega n) : Omega n := (ω.1, truncS m ω.2)

theorem truncS_meas {n : ℕ} (m : ℕ) : Measurable (truncS (n := n) m) := by
  unfold truncS
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j < m
  · simp only [h, if_true]; exact measurable_pi_apply j
  · simp only [h, if_false]; exact measurable_const

theorem trunc_meas {n : ℕ} (m : ℕ) : Measurable (trunc (n := n) m) :=
  measurable_fst.prodMk ((truncS_meas m).comp measurable_snd)

theorem chain_trunc (n : ℕ) (l : ℝ) {m j : ℕ} (hj : j ≤ m) (ω : Omega n) :
    chain f n l j (trunc m ω) = chain f n l j ω := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [A_chain_succ, A_chain_succ, ih (by omega)]
    congr 1
    show truncS m ω.2 j = ω.2 j
    simp [truncS, show j < m by omega]

theorem trunc_trunc {n : ℕ} {i m : ℕ} (him : i ≤ m) (ω : Omega n) :
    trunc i (trunc m ω) = trunc i ω := by
  simp only [trunc, Prod.mk.injEq, true_and]
  funext j; unfold truncS; split_ifs with h1 h2 <;> first | rfl | omega

theorem truncS_indep (n : ℕ) (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => innovLaw n)).map (fun s => (truncS m s, s m)) =
      ((Measure.infinitePi (fun _ : ℕ => innovLaw n)).map (truncS m)).prod (innovLaw n) := by
  set ν := Measure.infinitePi (fun _ : ℕ => innovLaw n)
  have hind : iIndepFun (fun (i : ℕ) (s : ℕ → Inn n) => s i) ν := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    simp only [ν, Measure.infinitePi_map_eval]
    exact Measure.map_id
  have h2 := hind.indepFun_finset (Finset.range m) {m} (by simp) (fun i => measurable_pi_apply i)
  let G1 : ((Finset.range m) → Inn n) → (ℕ → Inn n) :=
    fun g j => if h : j < m then g ⟨j, by simp [h]⟩ else (0, 0)
  let G2 : (({m} : Finset ℕ) → Inn n) → Inn n := fun g => g ⟨m, by simp⟩
  have hG1 : Measurable G1 := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases h : j < m
    · simp only [G1, h, dite_true]; exact measurable_pi_apply _
    · simp only [G1, h, dite_false]; exact measurable_const
  have hG2 : Measurable G2 := measurable_pi_apply _
  have h3 := h2.comp hG1 hG2
  have e1 : (G1 ∘ fun (s : ℕ → Inn n) (i : (Finset.range m)) => s i) = truncS m := by
    funext s j; simp only [Function.comp, G1, truncS]; split_ifs <;> rfl
  have e2 : (G2 ∘ fun (s : ℕ → Inn n) (i : ({m} : Finset ℕ)) => s i) = fun s => s m := rfl
  rw [e1, e2] at h3
  rw [(indepFun_iff_map_prod_eq_prod_map_map (truncS_meas m).aemeasurable
    (measurable_pi_apply m).aemeasurable).1 h3]
  simp only [ν, Measure.infinitePi_map_eval]

theorem trunc_indep (hf : IsRegularTarget f) (n : ℕ) (m : ℕ) :
    (chainLaw f n).map (fun ω => (trunc m ω, ω.2 m)) =
      ((chainLaw f n).map (trunc m)).prod (innovLaw n) := by
  have := A_target_prob hf n
  set ν := Measure.infinitePi (fun _ : ℕ => innovLaw n)
  have hA : (fun ω : Omega n => (trunc m ω, ω.2 m)) =
      (MeasurableEquiv.prodAssoc.symm) ∘ (Prod.map id (fun s => (truncS m s, s m))) := by
    funext ω; rfl
  have hB : (trunc (n := n) m) = Prod.map id (truncS m) := by funext ω; rfl
  unfold chainLaw
  rw [hA, hB, ← Measure.map_map (MeasurableEquiv.measurable _)
      (measurable_id.prodMap ((truncS_meas m).prodMk (measurable_pi_apply m))),
    ← Measure.map_prod_map _ _ measurable_id ((truncS_meas m).prodMk (measurable_pi_apply m)),
    ← Measure.map_prod_map _ _ measurable_id (truncS_meas m), Measure.map_id, truncS_indep,
    ← Measure.prodAssoc_prod, Measure.map_map (MeasurableEquiv.measurable _)
      (MeasurableEquiv.measurable _)]
  simp

theorem cond_integral (hf : IsRegularTarget f) (n : ℕ) (m : ℕ) (F : Omega n × Inn n → ℝ)
    (hF : Measurable F) (hint : Integrable (fun ω => F (trunc m ω, ω.2 m)) (chainLaw f n)) :
    ∫ ω, F (trunc m ω, ω.2 m) ∂(chainLaw f n) =
      ∫ ω, (∫ e, F (trunc m ω, e) ∂(innovLaw n)) ∂(chainLaw f n) := by
  have hmeas : Measurable (fun ω : Omega n => (trunc m ω, ω.2 m)) :=
    (trunc_meas m).prodMk ((measurable_pi_apply m).comp measurable_snd)
  have h1 : ∫ ω, F (trunc m ω, ω.2 m) ∂(chainLaw f n) =
      ∫ p, F p ∂((chainLaw f n).map (fun ω => (trunc m ω, ω.2 m))) :=
    (integral_map hmeas.aemeasurable hF.aestronglyMeasurable).symm
  have hint' : Integrable F ((chainLaw f n).map (fun ω => (trunc m ω, ω.2 m))) :=
    (integrable_map_measure hF.aestronglyMeasurable hmeas.aemeasurable).2 hint
  have := A_chainLaw_prob hf n
  have : IsProbabilityMeasure ((chainLaw f n).map (trunc m)) :=
    Measure.isProbabilityMeasure_map (trunc_meas m).aemeasurable
  rw [h1]
  rw [trunc_indep hf n m] at hint' ⊢
  rw [integral_prod _ hint']
  exact integral_map (trunc_meas m).aemeasurable
    (hF.stronglyMeasurable.integral_prod_right').aestronglyMeasurable

end Roberts1997.RWM.I


namespace Roberts1997.RWM.I

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

theorem target_eq_withDensity (hf : IsRegularTarget f) (n : ℕ) :
    target f n = volume.withDensity (fun x => ENNReal.ofReal (targetDens f n x)) := by
  have hfi := A_f_integrable hf
  have : ∀ _ : Fin n, IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (f y))) :=
    fun _ => isFiniteMeasure_withDensity_ofReal hfi.2
  unfold target
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have h1 : ∀ x : Fin n → ℝ, (univ.pi s).indicator (fun x => ENNReal.ofReal (targetDens f n x)) x
      = ENNReal.ofReal (∏ i, (s i).indicator f (x i)) := by
    intro x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      unfold targetDens
      congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), ENNReal.ofReal_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [h1]
  have hint : ∀ i, Integrable ((s i).indicator f) := fun i => hfi.indicator (hs i)
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [volume_pi, integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [withDensity_apply _ (hs i), integral_indicator (hs i),
        ofReal_integral_eq_lintegral_ofReal hfi.integrableOn
          (Eventually.of_forall fun y => (hf.pos y).le)]
    · intro i _
      exact integral_nonneg fun y => indicator_nonneg (fun z _ => (hf.pos z).le) y
  · rw [volume_pi]; exact Integrable.fintype_prod hint
  · exact Eventually.of_forall fun x =>
      Finset.prod_nonneg fun i _ => indicator_nonneg (fun z _ => (hf.pos z).le) _

noncomputable abbrev gam (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1

theorem gam_neg (n : ℕ) : (gam n).map (fun ξ => -ξ) = gam n := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (f := fun _ (y : ℝ) => -y) (fun _ => measurable_neg.aemeasurable)
  have e : (fun ξ : Fin n → ℝ => -ξ) = fun x i => -(x i) := rfl
  rw [e, h]
  simp only [gaussianReal_map_neg, neg_zero]

theorem mul_min_div {a b : ℝ} (ha : 0 < a) : a * min 1 (b / a) = min a b := by
  rw [mul_min_of_nonneg _ _ ha.le, mul_one, mul_div_cancel₀ _ ha.ne']

theorem detailed_balance (hf : IsRegularTarget f) (n : ℕ) (c : ℝ) (B : Set (Fin n → ℝ))
    (hB : MeasurableSet B) :
    ∫⁻ x, ∫⁻ ξ, ENNReal.ofReal (accept f n x (x + c • ξ)) *
        B.indicator 1 (x + c • ξ) ∂(gam n) ∂(target f n) =
    ∫⁻ x, ∫⁻ ξ, ENNReal.ofReal (accept f n x (x + c • ξ)) *
        B.indicator 1 x ∂(gam n) ∂(target f n) := by
  set p := targetDens f n
  have hp := A_targetDens_meas hf n
  have hacc := A_accept_meas hf n
  have hind : Measurable (B.indicator (1 : (Fin n → ℝ) → ℝ≥0∞)) := measurable_one.indicator hB

  have key : ∀ g : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ), Measurable g →
      ∫⁻ x, ∫⁻ ξ, ENNReal.ofReal (accept f n x (x + c • ξ)) * B.indicator 1 (g (x, ξ))
        ∂(gam n) ∂(target f n) =
      ∫⁻ ξ, ∫⁻ x, ENNReal.ofReal (min (p x) (p (x + c • ξ))) * B.indicator 1 (g (x, ξ))
        ∂volume ∂(gam n) := by
    intro g hg
    have hF : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
        ENNReal.ofReal (accept f n q.1 (q.1 + c • q.2)) * B.indicator 1 (g q)) :=
      (ENNReal.measurable_ofReal.comp (hacc.comp (measurable_fst.prodMk (by fun_prop)))).mul
        (hind.comp hg)
    have hG : Measurable (fun x => ∫⁻ ξ, ENNReal.ofReal (accept f n x (x + c • ξ)) *
        B.indicator 1 (g (x, ξ)) ∂(gam n)) := hF.lintegral_prod_right'
    rw [target_eq_withDensity hf n,
      lintegral_withDensity_eq_lintegral_mul _ (f := fun x => ENNReal.ofReal (targetDens f n x))
        (ENNReal.measurable_ofReal.comp hp) hG]
    have e : ∀ x, ((fun x => ENNReal.ofReal (targetDens f n x)) * (fun x => ∫⁻ ξ,
        ENNReal.ofReal (accept f n x (x + c • ξ)) * B.indicator 1 (g (x, ξ)) ∂(gam n))) x =
        ∫⁻ ξ, ENNReal.ofReal (min (p x) (p (x + c • ξ))) * B.indicator 1 (g (x, ξ)) ∂(gam n) := by
      intro x
      simp only [Pi.mul_apply]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ξ => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (A_targetDens_pos hf n x).le]
      unfold accept
      rw [mul_min_div (A_targetDens_pos hf n x)]
    rw [lintegral_congr e]
    have hM : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
        ENNReal.ofReal (min (p q.1) (p (q.1 + c • q.2))) * B.indicator 1 (g q)) :=
      (ENNReal.measurable_ofReal.comp ((hp.comp measurable_fst).min
          (hp.comp (measurable_fst.add (measurable_snd.const_smul c))))).mul (hind.comp hg)
    exact lintegral_lintegral_swap hM.aemeasurable
  rw [key (fun q => q.1 + c • q.2) (by fun_prop), key (fun q => q.1) measurable_fst]

  set H : (Fin n → ℝ) → ℝ≥0∞ := fun ξ =>
    ∫⁻ z, ENNReal.ofReal (min (p z) (p (z + c • ξ))) * B.indicator 1 z ∂volume
  have hH : Measurable H := by
    refine Measurable.lintegral_prod_left' (f := fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      ENNReal.ofReal (min (p q.1) (p (q.1 + c • q.2))) * B.indicator 1 q.1) ?_
    exact (ENNReal.measurable_ofReal.comp ((hp.comp measurable_fst).min
      (hp.comp (by fun_prop)))).mul (hind.comp measurable_fst)
  have htr : ∀ ξ, ∫⁻ x, ENNReal.ofReal (min (p x) (p (x + c • ξ))) *
      B.indicator 1 (x + c • ξ) ∂volume = H (-ξ) := by
    intro ξ
    have := lintegral_add_right_eq_self (μ := (volume : Measure (Fin n → ℝ)))
      (fun z => ENNReal.ofReal (min (p (z - c • ξ)) (p z)) * B.indicator 1 z) (c • ξ)
    simp only [add_sub_cancel_right] at this
    rw [this]
    refine lintegral_congr fun z => ?_
    rw [min_comm, smul_neg, ← sub_eq_add_neg]
  simp_rw [htr]
  have := lintegral_map (μ := gam n) hH (measurable_neg : Measurable fun ξ : Fin n → ℝ => -ξ)
  rw [gam_neg] at this
  rw [← this]

theorem unif_lt (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (volume : Measure unitInterval) {u | (u : ℝ) < a} = ENNReal.ofReal a := by
  have : {u : unitInterval | (u : ℝ) < a} = Iio ⟨a, h0, h1⟩ := by
    ext u; simp [Subtype.mk_lt_mk, ← Subtype.coe_lt_coe]
  rw [this, unitInterval.volume_Iio]

theorem unif_not_lt (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (volume : Measure unitInterval) {u | ¬ (u : ℝ) < a} = ENNReal.ofReal (1 - a) := by
  have : {u : unitInterval | ¬ (u : ℝ) < a} = Ici ⟨a, h0, h1⟩ := by
    ext u; simp [not_lt, ← Subtype.coe_le_coe]
  rw [this, unitInterval.volume_Ici]

theorem one_step_invariant (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    ((target f n).prod (innovLaw n)).map (fun q => step f n l q.1 q.2) = target f n := by
  have := A_target_prob hf n
  set c := Real.sqrt (sigmaSq n l) with hc
  have hacc := A_accept_meas hf n
  ext B hB
  have hind : Measurable (B.indicator (1 : (Fin n → ℝ) → ℝ≥0∞)) := measurable_one.indicator hB
  rw [Measure.map_apply (A_step_meas hf n l) hB, Measure.prod_apply (A_step_meas hf n l hB)]
  have hu : ∀ x ξ, (volume : Measure unitInterval) {u | step f n l x (ξ, u) ∈ B} =
      ENNReal.ofReal (accept f n x (x + c • ξ)) * B.indicator 1 (x + c • ξ) +
      ENNReal.ofReal (1 - accept f n x (x + c • ξ)) * B.indicator 1 x := by
    intro x ξ
    have h0 := A_accept_nonneg hf n x (x + c • ξ)
    have h1 := A_accept_le_one (f := f) n x (x + c • ξ)
    by_cases hy : x + c • ξ ∈ B <;> by_cases hx : x ∈ B
    · have hset : {u : unitInterval | step f n l x (ξ, u) ∈ B} = univ := by
        ext u; by_cases hu : (u : ℝ) < accept f n x (x + c • ξ) <;> simp [step, ← hc, hu, hy, hx] <;> linarith
      rw [hset, measure_univ, indicator_of_mem hy, indicator_of_mem hx]
      simp only [Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add h0 (by linarith)]
      simp
    · have hset : {u : unitInterval | step f n l x (ξ, u) ∈ B} =
          {u : unitInterval | (u : ℝ) < accept f n x (x + c • ξ)} := by
        ext u; by_cases hu : (u : ℝ) < accept f n x (x + c • ξ) <;> simp [step, ← hc, hu, hy, hx] <;> linarith
      rw [hset, unif_lt _ h0 h1, indicator_of_mem hy, indicator_of_notMem hx]
      simp
    · have hset : {u : unitInterval | step f n l x (ξ, u) ∈ B} =
          {u : unitInterval | ¬ (u : ℝ) < accept f n x (x + c • ξ)} := by
        ext u; by_cases hu : (u : ℝ) < accept f n x (x + c • ξ) <;> simp [step, ← hc, hu, hy, hx] <;> linarith
      rw [hset, unif_not_lt _ h0 h1, indicator_of_notMem hy, indicator_of_mem hx]
      simp
    · have hset : {u : unitInterval | step f n l x (ξ, u) ∈ B} = ∅ := by
        ext u; by_cases hu : (u : ℝ) < accept f n x (x + c • ξ) <;> simp [step, ← hc, hu, hy, hx] <;> linarith
      rw [hset, measure_empty, indicator_of_notMem hy, indicator_of_notMem hx]
      simp
  have hin : ∀ x, (innovLaw n) (Prod.mk x ⁻¹' ((fun q => step f n l q.1 q.2) ⁻¹' B)) =
      ∫⁻ ξ, (ENNReal.ofReal (accept f n x (x + c • ξ)) * B.indicator 1 (x + c • ξ) +
        ENNReal.ofReal (1 - accept f n x (x + c • ξ)) * B.indicator 1 x) ∂(gam n) := by
    intro x
    unfold innovLaw
    rw [Measure.prod_apply]
    · exact lintegral_congr fun ξ => hu x ξ
    · exact (A_step_meas hf n l).comp measurable_prodMk_left hB
  simp_rw [hin]
  have hm1 : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      ENNReal.ofReal (accept f n q.1 (q.1 + c • q.2)) * B.indicator 1 (q.1 + c • q.2)) :=
    (ENNReal.measurable_ofReal.comp (hacc.comp (measurable_fst.prodMk (by fun_prop)))).mul
      (hind.comp (by fun_prop))
  have hm2 : ∀ g : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ), Measurable g →
      Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      ENNReal.ofReal (1 - accept f n q.1 (q.1 + c • q.2)) * B.indicator 1 (g q)) := fun g hg =>
    (ENNReal.measurable_ofReal.comp (measurable_const.sub
      (hacc.comp (measurable_fst.prodMk (by fun_prop))))).mul (hind.comp hg)
  have hm3 : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      ENNReal.ofReal (accept f n q.1 (q.1 + c • q.2)) * B.indicator 1 q.1) :=
    (ENNReal.measurable_ofReal.comp (hacc.comp (measurable_fst.prodMk (by fun_prop)))).mul
      (hind.comp measurable_fst)
  have e1 : ∀ x, ∫⁻ ξ, (ENNReal.ofReal (accept f n x (x + c • ξ)) * B.indicator 1 (x + c • ξ) +
        ENNReal.ofReal (1 - accept f n x (x + c • ξ)) * B.indicator 1 x) ∂(gam n) =
      ∫⁻ ξ, ENNReal.ofReal (accept f n x (x + c • ξ)) * B.indicator 1 (x + c • ξ) ∂(gam n) +
      ∫⁻ ξ, ENNReal.ofReal (1 - accept f n x (x + c • ξ)) * B.indicator 1 x ∂(gam n) :=
    fun x => lintegral_add_left ((ENNReal.measurable_ofReal.comp (hacc.comp (measurable_const.prodMk
        (measurable_const.add (measurable_id.const_smul c))))).mul
        (hind.comp (measurable_const.add (measurable_id.const_smul c)))) _
  simp_rw [e1]
  have hm1' : Measurable (fun x => ∫⁻ ξ, ENNReal.ofReal (accept f n x (x + c • ξ)) *
      B.indicator 1 (x + c • ξ) ∂(gam n)) := hm1.lintegral_prod_right'
  have hm3' : Measurable (fun x => ∫⁻ ξ, ENNReal.ofReal (accept f n x (x + c • ξ)) *
      B.indicator 1 x ∂(gam n)) := hm3.lintegral_prod_right'
  rw [lintegral_add_left hm1', detailed_balance hf n c B hB, ← lintegral_add_left hm3']
  have e2 : ∀ x, ∫⁻ ξ, ENNReal.ofReal (accept f n x (x + c • ξ)) * B.indicator 1 x ∂(gam n) +
      ∫⁻ ξ, ENNReal.ofReal (1 - accept f n x (x + c • ξ)) * B.indicator 1 x ∂(gam n) =
      B.indicator 1 x := by
    intro x
    have hx3 : Measurable (fun ξ => ENNReal.ofReal (accept f n x (x + c • ξ)) *
        B.indicator 1 x) :=
      (ENNReal.measurable_ofReal.comp (hacc.comp (measurable_const.prodMk
        (measurable_const.add (measurable_id.const_smul c))))).mul measurable_const
    rw [← lintegral_add_left hx3]
    have : ∀ ξ, ENNReal.ofReal (accept f n x (x + c • ξ)) * B.indicator 1 x +
        ENNReal.ofReal (1 - accept f n x (x + c • ξ)) * B.indicator 1 x = B.indicator 1 x := by
      intro ξ
      rw [← add_mul, ← ENNReal.ofReal_add (A_accept_nonneg hf n _ _)
        (by linarith [A_accept_le_one (f := f) n x (x + c • ξ)])]
      simp
    simp_rw [this, lintegral_const, measure_univ, mul_one]
  simp_rw [e2]
  rw [lintegral_indicator_one hB]

theorem chain_stat (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (m : ℕ) :
    Measure.map (chain f n l m) (chainLaw f n) = target f n := by
  induction m with
  | zero =>
    have := A_target_prob hf n
    show Measure.map Prod.fst _ = _
    unfold chainLaw; rw [Measure.map_fst_prod]; simp
  | succ m ih =>
    have hpair : (fun ω : Omega n => (chain f n l m ω, ω.2 m)) =
        (Prod.map (chain f n l m) id) ∘ (fun ω => (trunc m ω, ω.2 m)) := by
      funext ω; simp [chain_trunc n l (le_refl m)]
    have hc : chain f n l (m + 1) = (fun q => step f n l q.1 q.2) ∘
        (fun ω : Omega n => (chain f n l m ω, ω.2 m)) := rfl
    have hmt : Measurable (fun ω : Omega n => (trunc m ω, ω.2 m)) :=
      (trunc_meas m).prodMk ((measurable_pi_apply m).comp measurable_snd)
    have hchm := A_chain_meas hf n l m
    have := A_chainLaw_prob hf n
    have : IsProbabilityMeasure ((chainLaw f n).map (trunc m)) :=
      Measure.isProbabilityMeasure_map (trunc_meas m).aemeasurable
    have hpm : Measurable (fun ω : Omega n => (chain f n l m ω, ω.2 m)) :=
      hchm.prodMk ((measurable_pi_apply m).comp measurable_snd)
    rw [hc, ← Measure.map_map (A_step_meas hf n l) hpm, hpair,
      ← Measure.map_map (hchm.prodMap measurable_id) hmt, trunc_indep hf n m,
      ← Measure.map_prod_map _ _ hchm measurable_id, Measure.map_id,
      Measure.map_map hchm (trunc_meas m)]
    have : chain f n l m ∘ trunc m = chain f n l m := by
      funext ω; exact chain_trunc n l (le_refl m) ω
    rw [this, ih, one_step_invariant hf n l]

end Roberts1997.RWM.I



namespace Roberts1997.RWM.I

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

theorem B1_contDiff1_deriv (hf : IsRegularTarget f) : ContDiff ℝ 1 (deriv f) :=
  ContDiff.deriv' hf.contDiff

theorem B1_differentiable (hf : IsRegularTarget f) : Differentiable ℝ f :=
  hf.contDiff.differentiable (by norm_num)

theorem B1_differentiable_deriv (hf : IsRegularTarget f) : Differentiable ℝ (deriv f) :=
  (B1_contDiff1_deriv hf).differentiable (by norm_num)

theorem B1_f_continuous (hf : IsRegularTarget f) : Continuous f := hf.contDiff.continuous

theorem B1_deriv_continuous (hf : IsRegularTarget f) : Continuous (deriv f) :=
  (B1_contDiff1_deriv hf).continuous

theorem B1_deriv2_continuous (hf : IsRegularTarget f) : Continuous (deriv (deriv f)) :=
  (B1_contDiff1_deriv hf).continuous_deriv le_rfl

theorem B1_logD_contDiff (hf : IsRegularTarget f) : ContDiff ℝ 1 (logD f) := by
  have : logD f = deriv f / f := rfl
  rw [this]
  exact (B1_contDiff1_deriv hf).div (hf.contDiff.of_le (by norm_num)) (fun x => (hf.pos x).ne')

theorem B1_hasDerivAt_logf (hf : IsRegularTarget f) (y : ℝ) :
    HasDerivAt (fun z => Real.log (f z)) (logD f y) y :=
  ((B1_differentiable hf) y).hasDerivAt.log (hf.pos y).ne'

theorem B1_hasDerivAt_logD (hf : IsRegularTarget f) (y : ℝ) :
    HasDerivAt (logD f) (logD2 f y) y :=
  ((B1_logD_contDiff hf).differentiable (by norm_num) y).hasDerivAt

theorem B1_logD2_eq (hf : IsRegularTarget f) (y : ℝ) :
    logD2 f y = (deriv (deriv f) y * f y - deriv f y * deriv f y) / f y ^ 2 := by
  have h1 : HasDerivAt (deriv f) (deriv (deriv f) y) y :=
    ((B1_differentiable_deriv hf) y).hasDerivAt
  have h2 : HasDerivAt f (deriv f y) y := ((B1_differentiable hf) y).hasDerivAt
  have := h1.div h2 (hf.pos y).ne'
  exact this.deriv

theorem B1_logD_lip (hf : IsRegularTarget f) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ y z, |logD f y - logD f z| ≤ K * |y - z|) ∧ ∀ y, |logD2 f y| ≤ K := by
  obtain ⟨K, hK⟩ := hf.lipschitz_logDeriv
  have hK' : LipschitzWith K (logD f) := hK
  refine ⟨K, K.2, fun y z => ?_, fun y => ?_⟩
  · have := hK'.dist_le_mul y z
    simpa [Real.dist_eq] using this
  · have := norm_deriv_le_of_lipschitz (x₀ := y) hK'
    simpa [logD2] using this

theorem B1_mvt {g g' : ℝ → ℝ} (h : ℝ) (C : ℝ)
    (hd : ∀ t, HasDerivAt g (g' t) t) (hb : ∀ t ∈ uIcc 0 h, |g' t| ≤ C) :
    |g h - g 0| ≤ C * |h| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (s := uIcc 0 h) (x := 0) (y := h) (C := C) (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => by simpa using hb t ht) (convex_uIcc 0 h) (by simp) (by simp)
  simpa using this

theorem B1_abs_le_of_mem_uIcc {t h : ℝ} (ht : t ∈ uIcc 0 h) : |t| ≤ |h| := by
  rcases le_total 0 h with h0 | h0
  · rw [uIcc_of_le h0] at ht
    rw [abs_of_nonneg ht.1, abs_of_nonneg h0]; exact ht.2
  · rw [uIcc_of_ge h0] at ht
    rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1]

theorem B1_taylor1 (hf : IsRegularTarget f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y h : ℝ,
      |Real.log (f (y + h)) - Real.log (f y) - logD f y * h| ≤ K * h ^ 2 := by
  obtain ⟨K, hK0, hK, -⟩ := B1_logD_lip hf
  refine ⟨K, hK0, fun y h => ?_⟩
  have hd : ∀ t, HasDerivAt (fun t => Real.log (f (y + t)) - Real.log (f y) - logD f y * t)
      (logD f (y + t) - logD f y) t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.log (f (y + t))) (logD f (y + t)) t := by
      exact (B1_hasDerivAt_logf hf (y + t)).comp_const_add y t
    have h2 : HasDerivAt (fun t => logD f y * t) (logD f y) t := by
      simpa using (hasDerivAt_id t).const_mul (logD f y)
    exact (h1.sub_const (Real.log (f y))).sub h2
  have := B1_mvt (g := fun t => Real.log (f (y + t)) - Real.log (f y) - logD f y * t) h (K * |h|)
    hd (fun t ht => by
      have := hK (y + t) y
      rw [show y + t - y = t by ring] at this
      exact this.trans (mul_le_mul_of_nonneg_left (B1_abs_le_of_mem_uIcc ht) hK0))
  simp only [add_zero, sub_self, mul_zero, sub_zero] at this
  calc _ ≤ K * |h| * |h| := this
    _ = K * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

theorem B1_rem2_hasDeriv (hf : IsRegularTarget f) (y t : ℝ) :
    HasDerivAt (fun t => Real.log (f (y + t)) - Real.log (f y) - logD f y * t
      - logD2 f y * t ^ 2 / 2) (logD f (y + t) - logD f y - logD2 f y * t) t := by
  have h1 : HasDerivAt (fun t => Real.log (f (y + t))) (logD f (y + t)) t := by
    exact (B1_hasDerivAt_logf hf (y + t)).comp_const_add y t
  have h2 : HasDerivAt (fun t => logD f y * t) (logD f y) t := by
    simpa using (hasDerivAt_id t).const_mul (logD f y)
  have h3 : HasDerivAt (fun t => logD2 f y * t ^ 2 / 2) (logD2 f y * t) t := by
    exact (((hasDerivAt_pow 2 t).const_mul (logD2 f y)).div_const 2).congr_deriv
      (by ring)
  exact ((h1.sub_const (Real.log (f y))).sub h2).sub h3

theorem B1_logD_rem (hf : IsRegularTarget f) (y t C : ℝ)
    (hC : ∀ u ∈ uIcc 0 t, |logD2 f (y + u) - logD2 f y| ≤ C) :
    |logD f (y + t) - logD f y - logD2 f y * t| ≤ C * |t| := by
  have hd : ∀ u, HasDerivAt (fun u => logD f (y + u) - logD2 f y * u)
      (logD2 f (y + u) - logD2 f y) u := by
    intro u
    have h1 : HasDerivAt (fun u => logD f (y + u)) (logD2 f (y + u)) u := by
      exact (B1_hasDerivAt_logD hf (y + u)).comp_const_add y u
    have h2 : HasDerivAt (fun u => logD2 f y * u) (logD2 f y) u := by
      simpa using (hasDerivAt_id u).const_mul (logD2 f y)
    exact h1.sub h2
  have := B1_mvt (g := fun u => logD f (y + u) - logD2 f y * u) t C hd hC
  simp only [add_zero, mul_zero, sub_zero] at this
  convert this using 2; ring

theorem B1_taylor2 (hf : IsRegularTarget f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y h : ℝ,
      |Real.log (f (y + h)) - Real.log (f y) - logD f y * h - logD2 f y * h ^ 2 / 2|
        ≤ K * h ^ 2 := by
  obtain ⟨K, hK0, -, hK2⟩ := B1_logD_lip hf
  refine ⟨2 * K, by positivity, fun y h => ?_⟩
  have := B1_mvt h (2 * K * |h|) (B1_rem2_hasDeriv hf y) (fun t ht => by
    have := B1_logD_rem hf y t (2 * K) (fun u _ => by
      calc _ ≤ |logD2 f (y + u)| + |logD2 f y| := abs_sub _ _
        _ ≤ K + K := add_le_add (hK2 _) (hK2 _)
        _ = 2 * K := by ring)
    exact this.trans (mul_le_mul_of_nonneg_left (B1_abs_le_of_mem_uIcc ht) (by positivity)))
  simp only [add_zero, sub_self, mul_zero, zero_div, sub_zero, ne_eq] at this
  calc _ ≤ 2 * K * |h| * |h| := by simpa using this
    _ = 2 * K * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

theorem B1_taylor2_small (hf : IsRegularTarget f) (y ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      |Real.log (f (y + h)) - Real.log (f y) - logD f y * h - logD2 f y * h ^ 2 / 2|
        ≤ ε * h ^ 2 := by
  have hc : Continuous fun u => logD2 f (y + u) := by
    have : Continuous (logD2 f) := by
      have : logD2 f = deriv (logD f) := rfl
      rw [this]; exact (B1_logD_contDiff hf).continuous_deriv le_rfl
    fun_prop
  have := Metric.continuous_iff.1 hc 0 ε hε
  obtain ⟨δ, hδ, hδ'⟩ := this
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have := B1_mvt h (ε * |h|) (B1_rem2_hasDeriv hf y) (fun t ht => by
    have := B1_logD_rem hf y t ε (fun u hu => by
      have hu' : |u| < δ := lt_of_le_of_lt ((B1_abs_le_of_mem_uIcc hu).trans
        (B1_abs_le_of_mem_uIcc ht)) hh
      have := hδ' u (by simpa [Real.dist_eq] using hu')
      simpa [Real.dist_eq] using this.le)
    exact this.trans (mul_le_mul_of_nonneg_left (B1_abs_le_of_mem_uIcc ht) hε.le))
  simp only [add_zero, sub_self, mul_zero, zero_div, sub_zero] at this
  calc _ ≤ ε * |h| * |h| := by simpa using this
    _ = ε * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

end Roberts1997.RWM.I



namespace Roberts1997.RWM.I

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem B1_rest_eq (n : ℕ) (hn : 1 ≤ n) : rest n = Finset.univ.erase ⟨0, hn⟩ := by
  ext i; simp [rest, Fin.ext_iff]

theorem B1_card_rest (n : ℕ) (hn : 1 ≤ n) : ((rest n).card : ℝ) = n - 1 := by
  rw [B1_rest_eq n hn, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]

theorem B1_integral_pi_eval {ν : Measure ℝ} [IsProbabilityMeasure ν] (n : ℕ) (i : Fin n)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (x i) ∂(Measure.pi fun _ : Fin n => ν) = ∫ y, g y ∂ν := by
  have hev : Measure.map (fun ω : Fin n → ℝ => ω i) (Measure.pi fun _ : Fin n => ν) = ν :=
    (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
  rw [← integral_map (measurable_pi_apply i).aemeasurable (by rw [hev]; exact hg), hev]

theorem B1_pi_cheb {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg : MemLp g 2 ν)
    {m : ℝ} (hm : ∫ y, g y ∂ν = m) {η : ℝ} (hη : 0 < η) (n : ℕ) (hn : 2 ≤ n) :
    (Measure.pi fun _ : Fin n => ν) {x | η < |(∑ i ∈ rest n, g (x i)) / ((n : ℝ) - 1) - m|}
      ≤ ENNReal.ofReal (Var[g; ν] / (((n : ℝ) - 1) * η ^ 2)) := by
  set π := Measure.pi fun _ : Fin n => ν
  set X : Fin n → ℝ → ℝ := fun i => if i.val ≠ 0 then g else 0 with hXdef
  have hX : ∀ i, MemLp (X i) 2 ν := by
    intro i; simp only [hXdef]; split_ifs
    · exact hg
    · exact MemLp.zero
  set S : (Fin n → ℝ) → ℝ := ∑ i, fun ω => X i (ω i) with hSdef
  have hS : ∀ ω, S ω = ∑ i ∈ rest n, g (ω i) := by
    intro ω
    simp only [hSdef, Finset.sum_apply, rest, Finset.sum_filter, hXdef]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hcard := B1_card_rest n (by omega)
  have hvar : Var[S; π] = ((n : ℝ) - 1) * Var[g; ν] := by
    rw [hSdef, variance_sum_pi hX, ← hcard]
    have hh : ∑ i, Var[X i; ν] = ∑ i ∈ rest n, Var[g; ν] := by
      simp only [rest, Finset.sum_filter, hXdef]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [variance_zero]
    rw [hh, Finset.sum_const, nsmul_eq_mul]
  have hSmem : MemLp S 2 π := by
    rw [hSdef]
    exact memLp_finset_sum' _ fun i _ =>
      (hX i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => ν) i)
  have hmean : π[S] = ((n : ℝ) - 1) * m := by
    have : S = fun ω => ∑ i ∈ rest n, g (ω i) := funext hS
    rw [this, integral_finset_sum]
    · rw [Finset.sum_congr rfl fun i _ => B1_integral_pi_eval n i hg.aestronglyMeasurable,
        Finset.sum_const, hm, ← hcard, nsmul_eq_mul]
    · intro i _
      exact (measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp_of_integrable
        (hg.integrable one_le_two)
  have hc : 0 < ((n : ℝ) - 1) * η := by nlinarith
  have hcheb := meas_ge_le_variance_div_sq hSmem hc
  refine le_trans (measure_mono ?_) (hcheb.trans_eq ?_)
  · intro x hx
    simp only [Set.mem_setOf] at hx ⊢
    rw [hmean, hS]
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have : (∑ i ∈ rest n, g (x i)) / ((n : ℝ) - 1) - m
        = ((∑ i ∈ rest n, g (x i)) - ((n : ℝ) - 1) * m) / ((n : ℝ) - 1) := by
      field_simp
    rw [this, abs_div, abs_of_pos hpos, lt_div_iff₀ hpos] at hx
    linarith
  · rw [hvar]; congr 1
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    field_simp

theorem B1_tendsto_inv (V η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (V / (((n : ℝ) - 1) * η ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) - 1) * η ^ 2) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop |>.congr
      (fun n => by ring)).atTop_mul_const (by positivity)
  have h2 : Tendsto (fun n : ℕ => V / (((n : ℝ) - 1) * η ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  simpa using (ENNReal.tendsto_ofReal h2)

theorem B1_pi_lln {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg : MemLp g 2 ν)
    {m : ℝ} (hm : ∫ y, g y ∂ν = m) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν)
      {x | η < |(∑ i ∈ rest n, g (x i)) / ((n : ℝ) - 1) - m|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (B1_tendsto_inv (Var[g; ν]) η hη) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact B1_pi_cheb hg hm hη n hn

end Roberts1997.RWM.I



namespace Roberts1997.RWM.I

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

theorem B1_f_integrable (hf : IsRegularTarget f) : Integrable f := by
  by_contra h
  have := hf.integral_eq_one
  rw [integral_undef h] at this
  norm_num at this

theorem B1_fLaw_eq (f : ℝ → ℝ) :
    fLaw f = volume.withDensity (fun y => ((f y).toNNReal : ℝ≥0∞)) := rfl

theorem B1_fLaw_prob (hf : IsRegularTarget f) : IsProbabilityMeasure (fLaw f) := by
  constructor
  rw [fLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (B1_f_integrable hf)
      (ae_of_all _ fun x => (hf.pos x).le), hf.integral_eq_one, ENNReal.ofReal_one]

theorem B1_fmeas (hf : IsRegularTarget f) : Measurable fun y => (f y).toNNReal :=
  (B1_f_continuous hf).measurable.real_toNNReal

theorem B1_integral_fLaw (hf : IsRegularTarget f) (g : ℝ → ℝ) :
    ∫ y, g y ∂(fLaw f) = ∫ y, f y * g y := by
  rw [B1_fLaw_eq, integral_withDensity_eq_integral_smul (B1_fmeas hf)]
  congr 1; funext y
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hf.pos y).le]

theorem B1_integrable_fLaw (hf : IsRegularTarget f) {g : ℝ → ℝ} :
    Integrable g (fLaw f) ↔ Integrable (fun y => f y * g y) := by
  rw [B1_fLaw_eq, integrable_withDensity_iff_integrable_smul (B1_fmeas hf)]
  apply integrable_congr
  exact ae_of_all _ fun y => by
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hf.pos y).le]

theorem B1_logD_pow_int (hf : IsRegularTarget f) (k : ℕ) (hk : k ≤ 8) :
    Integrable (fun y => f y * |logD f y| ^ k) := by
  refine Integrable.mono' ((B1_f_integrable hf).add hf.A1) ?_ (ae_of_all _ fun y => ?_)
  · exact ((B1_f_continuous hf).mul ((B1_logD_contDiff hf).continuous.abs.pow k)).aestronglyMeasurable
  · have hfy := hf.pos y
    have ha : |logD f y| ^ k ≤ 1 + (logD f y) ^ 8 := by
      rcases le_or_gt (|logD f y|) 1 with h | h
      · have : |logD f y| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) h
        nlinarith [pow_two_nonneg ((logD f y) ^ 4)]
      · have h1 : |logD f y| ^ k ≤ |logD f y| ^ 8 := pow_le_pow_right₀ h.le hk
        have : |logD f y| ^ 8 = (logD f y) ^ 8 := by
          rw [show (8:ℕ) = 2 * 4 from rfl, pow_mul, pow_mul, sq_abs]
        linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    show f y * |logD f y| ^ k ≤ f y + (deriv f y / f y) ^ 8 * f y
    have : (deriv f y / f y) = logD f y := rfl
    rw [this]; nlinarith

theorem B1_logD_sq_int (hf : IsRegularTarget f) : Integrable (fun y => logD f y ^ 2 * f y) := by
  refine (B1_logD_pow_int hf 2 (by norm_num)).congr (ae_of_all _ fun y => ?_)
  simp only [sq_abs]; ring

theorem B1_deriv_int (hf : IsRegularTarget f) : Integrable (deriv f) := by
  refine (B1_logD_pow_int hf 1 (by norm_num)).mono' (B1_deriv_continuous hf).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hfy := hf.pos y
  have : deriv f y = f y * logD f y := by unfold logD; field_simp
  rw [Real.norm_eq_abs, this, abs_mul, abs_of_pos hfy, pow_one]

theorem B1_logD2_mul_f (hf : IsRegularTarget f) (y : ℝ) :
    f y * logD2 f y = deriv (deriv f) y - logD f y ^ 2 * f y := by
  rw [B1_logD2_eq hf]; unfold logD
  have := hf.pos y
  field_simp

theorem B1_int_logD2 (hf : IsRegularTarget f) : ∫ y, f y * logD2 f y = -fisherI f := by
  obtain ⟨K, hK0, -, hK2⟩ := B1_logD_lip hf
  have hc2 : Continuous (logD2 f) := (B1_logD_contDiff hf).continuous_deriv le_rfl
  have hint1 : Integrable (fun y => f y * logD2 f y) := by
    refine Integrable.mono' ((B1_f_integrable hf).const_mul K)
      ((B1_f_continuous hf).mul hc2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf.pos y), mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK2 y) (hf.pos y).le
  have h2 : Integrable (deriv (deriv f)) := by
    refine (hint1.add (B1_logD_sq_int hf)).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply, B1_logD2_mul_f hf]; ring
  have h0 : ∫ y, deriv (deriv f) y = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => ((B1_differentiable_deriv hf) x).hasDerivAt) h2 (B1_deriv_int hf)
  simp_rw [B1_logD2_mul_f hf]
  rw [integral_sub h2 (B1_logD_sq_int hf), h0]
  simp [fisherI, logD]

end Roberts1997.RWM.I

namespace Roberts1997.RWM.I

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem I_pow_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hm : AEStronglyMeasurable X μ) (h4 : Integrable (fun ω => X ω ^ 4) μ)
    (p : ℕ) (hp : p ≤ 4) : Integrable (fun ω => X ω ^ p) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h4) (hm.pow p) (ae_of_all _ fun ω => ?_)
  show ‖X ω ^ p‖ ≤ 1 + X ω ^ 4
  rw [Real.norm_eq_abs, abs_pow]
  have h4' : |X ω| ^ 4 = X ω ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rcases le_or_gt (|X ω|) 1 with h | h
  · have := pow_le_one₀ (n := p) (abs_nonneg (X ω)) h
    have : 0 ≤ X ω ^ 4 := by positivity
    linarith
  · have := pow_le_pow_right₀ h.le hp
    linarith

theorem I_indep_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T Y : Ω → ℝ} (hTY : IndepFun T Y μ) (hT : Measurable T) (hY : Measurable Y)
    (hT4 : Integrable (fun ω => T ω ^ 4) μ) (hY4 : Integrable (fun ω => Y ω ^ 4) μ)
    (p q : ℕ) (hp : p ≤ 4) (hq : q ≤ 4) :
    Integrable (fun ω => T ω ^ p * Y ω ^ q) μ ∧
      ∫ ω, T ω ^ p * Y ω ^ q ∂μ = (∫ ω, T ω ^ p ∂μ) * ∫ ω, Y ω ^ q ∂μ := by
  have h : IndepFun (fun ω => T ω ^ p) (fun ω => Y ω ^ q) μ :=
    hTY.comp (φ := fun x : ℝ => x ^ p) (ψ := fun x : ℝ => x ^ q) (by fun_prop) (by fun_prop)
  have iT := I_pow_int hT.aestronglyMeasurable hT4 p hp
  have iY := I_pow_int hY.aestronglyMeasurable hY4 q hq
  exact ⟨h.integrable_mul iT iY,
    h.integral_mul_eq_mul_integral iT.aestronglyMeasurable iY.aestronglyMeasurable⟩

theorem I_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T Y : Ω → ℝ} (hTY : IndepFun T Y μ) (hT : Measurable T) (hY : Measurable Y)
    (hT4 : Integrable (fun ω => T ω ^ 4) μ) (hY4 : Integrable (fun ω => Y ω ^ 4) μ)
    (hT0 : ∫ ω, T ω ∂μ = 0) (hY0 : ∫ ω, Y ω ∂μ = 0) :
    Integrable (fun ω => (T ω + Y ω) ^ 4) μ ∧ ∫ ω, (T ω + Y ω) ∂μ = 0 ∧
      ∫ ω, (T ω + Y ω) ^ 2 ∂μ = ∫ ω, T ω ^ 2 ∂μ + ∫ ω, Y ω ^ 2 ∂μ ∧
      ∫ ω, (T ω + Y ω) ^ 4 ∂μ = ∫ ω, T ω ^ 4 ∂μ
        + 6 * ((∫ ω, T ω ^ 2 ∂μ) * ∫ ω, Y ω ^ 2 ∂μ) + ∫ ω, Y ω ^ 4 ∂μ := by
  obtain ⟨i40, e40⟩ := I_indep_mul hTY hT hY hT4 hY4 4 0 le_rfl (by norm_num)
  obtain ⟨i31, e31⟩ := I_indep_mul hTY hT hY hT4 hY4 3 1 (by norm_num) (by norm_num)
  obtain ⟨i22, e22⟩ := I_indep_mul hTY hT hY hT4 hY4 2 2 (by norm_num) (by norm_num)
  obtain ⟨i13, e13⟩ := I_indep_mul hTY hT hY hT4 hY4 1 3 (by norm_num) (by norm_num)
  obtain ⟨i04, e04⟩ := I_indep_mul hTY hT hY hT4 hY4 0 4 (by norm_num) le_rfl
  obtain ⟨i11, e11⟩ := I_indep_mul hTY hT hY hT4 hY4 1 1 (by norm_num) (by norm_num)
  obtain ⟨i20, e20⟩ := I_indep_mul hTY hT hY hT4 hY4 2 0 (by norm_num) (by norm_num)
  obtain ⟨i02, e02⟩ := I_indep_mul hTY hT hY hT4 hY4 0 2 (by norm_num) (by norm_num)
  have a1 : ∫ ω, T ω ^ 1 ∂μ = 0 := by simpa using hT0
  have b1 : ∫ ω, Y ω ^ 1 ∂μ = 0 := by simpa using hY0
  have a0 : ∫ ω, T ω ^ 0 ∂μ = 1 := by simp
  have b0 : ∫ ω, Y ω ^ 0 ∂μ = 1 := by simp
  have hA : Integrable (fun ω => T ω ^ 4 * Y ω ^ 0) μ := i40
  have hB : Integrable (fun ω => 4 * (T ω ^ 3 * Y ω ^ 1)) μ := i31.const_mul 4
  have hC : Integrable (fun ω => 6 * (T ω ^ 2 * Y ω ^ 2)) μ := i22.const_mul 6
  have hD : Integrable (fun ω => 4 * (T ω ^ 1 * Y ω ^ 3)) μ := i13.const_mul 4
  have hE : Integrable (fun ω => T ω ^ 0 * Y ω ^ 4) μ := i04
  have hAB : Integrable (fun ω => T ω ^ 4 * Y ω ^ 0 + 4 * (T ω ^ 3 * Y ω ^ 1)) μ := hA.add hB
  have hABC : Integrable (fun ω => T ω ^ 4 * Y ω ^ 0 + 4 * (T ω ^ 3 * Y ω ^ 1)
      + 6 * (T ω ^ 2 * Y ω ^ 2)) μ := hAB.add hC
  have hABCD : Integrable (fun ω => T ω ^ 4 * Y ω ^ 0 + 4 * (T ω ^ 3 * Y ω ^ 1)
      + 6 * (T ω ^ 2 * Y ω ^ 2) + 4 * (T ω ^ 1 * Y ω ^ 3)) μ := hABC.add hD
  have hall : Integrable (fun ω => T ω ^ 4 * Y ω ^ 0 + 4 * (T ω ^ 3 * Y ω ^ 1)
      + 6 * (T ω ^ 2 * Y ω ^ 2) + 4 * (T ω ^ 1 * Y ω ^ 3) + T ω ^ 0 * Y ω ^ 4) μ := hABCD.add hE
  have ex4 : (fun ω => (T ω + Y ω) ^ 4) = fun ω => T ω ^ 4 * Y ω ^ 0 + 4 * (T ω ^ 3 * Y ω ^ 1)
      + 6 * (T ω ^ 2 * Y ω ^ 2) + 4 * (T ω ^ 1 * Y ω ^ 3) + T ω ^ 0 * Y ω ^ 4 := by
    funext ω; ring
  refine ⟨ex4 ▸ hall, ?_, ?_, ?_⟩
  · have iT1 : Integrable T μ := by
      simpa using I_pow_int hT.aestronglyMeasurable hT4 1 (by norm_num)
    have iY1 : Integrable Y μ := by
      simpa using I_pow_int hY.aestronglyMeasurable hY4 1 (by norm_num)
    rw [integral_add iT1 iY1, hT0, hY0, add_zero]
  · have hX : Integrable (fun ω => T ω ^ 2 * Y ω ^ 0) μ := i20
    have hX2 : Integrable (fun ω => 2 * (T ω ^ 1 * Y ω ^ 1)) μ := i11.const_mul 2
    have hX3 : Integrable (fun ω => T ω ^ 0 * Y ω ^ 2) μ := i02
    have ex2 : (fun ω => (T ω + Y ω) ^ 2) = fun ω => T ω ^ 2 * Y ω ^ 0
        + 2 * (T ω ^ 1 * Y ω ^ 1) + T ω ^ 0 * Y ω ^ 2 := by funext ω; ring
    have hX12 : Integrable (fun ω => T ω ^ 2 * Y ω ^ 0 + 2 * (T ω ^ 1 * Y ω ^ 1)) μ := hX.add hX2
    rw [ex2, integral_add hX12 hX3, integral_add hX hX2, integral_const_mul, e20, e11,
      e02, a1, a0, b0]
    ring
  · rw [ex4, integral_add hABCD hE, integral_add hABC hD, integral_add hAB hC,
      integral_add hA hB, integral_const_mul, integral_const_mul, integral_const_mul,
      e40, e31, e22, e13, e04, a1, b1, a0, b0]
    ring

theorem I_sum_moments {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ}
    (hg : Measurable g) (hg4 : Integrable (fun y => g y ^ 4) ν) (hg0 : ∫ y, g y ∂ν = 0)
    (s : Finset (Fin n)) :
    Integrable (fun x : Fin n → ℝ => (∑ i ∈ s, g (x i)) ^ 4) (Measure.pi fun _ => ν) ∧
      ∫ x, (∑ i ∈ s, g (x i)) ∂(Measure.pi fun _ => ν) = 0 ∧
      ∫ x, (∑ i ∈ s, g (x i)) ^ 2 ∂(Measure.pi fun _ => ν) = s.card * ∫ y, g y ^ 2 ∂ν ∧
      ∫ x, (∑ i ∈ s, g (x i)) ^ 4 ∂(Measure.pi fun _ => ν)
        ≤ s.card * ∫ y, g y ^ 4 ∂ν + 3 * (s.card : ℝ) ^ 2 * (∫ y, g y ^ 2 ∂ν) ^ 2 := by
  classical
  set π := Measure.pi fun _ : Fin n => ν
  have hev : ∀ i : Fin n, ∀ {h : ℝ → ℝ}, AEStronglyMeasurable h ν →
      ∫ x, h (x i) ∂π = ∫ y, h y ∂ν := fun i _ hh => B1_integral_pi_eval n i hh
  have hgm : ∀ k : ℕ, AEStronglyMeasurable (fun y => g y ^ k) ν :=
    fun k => (hg.pow_const k).aestronglyMeasurable
  have hind := iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => g)
    (fun _ => hg.aemeasurable)
  have hmeas : ∀ i : Fin n, Measurable fun x : Fin n → ℝ => g (x i) :=
    fun i => hg.comp (measurable_pi_apply i)
  have v0 : 0 ≤ ∫ y, g y ^ 2 ∂ν := integral_nonneg fun y => sq_nonneg _
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih4, ih1, ih2, ih3⟩ := ih
    have hTY0 := hind.indepFun_finsetSum_of_notMem (fun i => hmeas i) ha
    have hfun : (∑ j ∈ s, fun x : Fin n → ℝ => g (x j)) = fun x => ∑ j ∈ s, g (x j) := by
      funext x; simp [Finset.sum_apply]
    rw [hfun] at hTY0
    have hTm : Measurable fun x : Fin n → ℝ => ∑ j ∈ s, g (x j) :=
      Finset.measurable_sum _ fun j _ => hmeas j
    have hY4 : Integrable (fun x : Fin n → ℝ => g (x a) ^ 4) π :=
      (measurePreserving_eval (fun _ : Fin n => ν) a).integrable_comp_of_integrable hg4
    have hY0 : ∫ x, g (x a) ∂π = 0 := by rw [hev a hg.aestronglyMeasurable, hg0]
    obtain ⟨j4, j1, j2, j3⟩ := I_step hTY0 hTm (hmeas a) ih4 hY4 ih1 hY0
    have hsum : ∀ x : Fin n → ℝ, ∑ i ∈ insert a s, g (x i) = ∑ j ∈ s, g (x j) + g (x a) := by
      intro x; rw [Finset.sum_insert ha, add_comm]
    simp only [hsum]
    rw [Finset.card_insert_of_notMem ha]
    refine ⟨j4, j1, ?_, ?_⟩
    · rw [j2, ih2, hev a (hgm 2)]; push_cast; ring
    · rw [j3, ih2, hev a (hgm 2), hev a (hgm 4)]
      have hM : 0 ≤ ∫ y, g y ^ 4 ∂ν := integral_nonneg fun y => by positivity
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (mul_nonneg v0 v0)]

theorem I_tail {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ}
    (hg : Measurable g) (hg4 : Integrable (fun y => g y ^ 4) ν) (hg0 : ∫ y, g y ∂ν = 0)
    {η : ℝ} (hη : 0 < η) (hn : 2 ≤ n) :
    (Measure.pi fun _ : Fin n => ν) {x | η ≤ |(∑ i ∈ rest n, g (x i)) / ((n : ℝ) - 1)|}
      ≤ ENNReal.ofReal ((∫ y, g y ^ 4 ∂ν + 3 * (∫ y, g y ^ 2 ∂ν) ^ 2)
          / (η ^ 4 * ((n : ℝ) - 1) ^ 2)) := by
  obtain ⟨h4, -, -, h3⟩ := I_sum_moments (n := n) hg hg4 hg0 (rest n)
  rw [B1_card_rest n (by omega)] at h3
  have hM : 0 ≤ ∫ y, g y ^ 4 ∂ν := integral_nonneg fun y => by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set π := Measure.pi fun _ : Fin n => ν
  set M := ∫ y, g y ^ 4 ∂ν
  set v := ∫ y, g y ^ 2 ∂ν
  set c := (n : ℝ) - 1
  set S : (Fin n → ℝ) → ℝ := fun x => ∑ i ∈ rest n, g (x i)
  have hX4 : Integrable (fun x => (S x / c) ^ 4) π := by
    refine (h4.div_const (c ^ 4)).congr (ae_of_all _ fun x => ?_)
    simp only [S, div_pow]
  have hint : ∫ x, (S x / c) ^ 4 ∂π = (∫ x, S x ^ 4 ∂π) / c ^ 4 := by
    simp only [div_pow]; exact integral_div _ _
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => by positivity) hX4 (η ^ 4)
  have hsub : {x | η ≤ |S x / c|} ⊆ {x | η ^ 4 ≤ (S x / c) ^ 4} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    have : η ^ 4 ≤ |S x / c| ^ 4 := pow_le_pow_left₀ hη.le hx 4
    rwa [show |S x / c| ^ 4 = (S x / c) ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
      at this
  have hc0 : 0 < c := by linarith
  calc π {x | η ≤ |S x / c|} ≤ π {x | η ^ 4 ≤ (S x / c) ^ 4} := measure_mono hsub
    _ = ENNReal.ofReal (π.real {x | η ^ 4 ≤ (S x / c) ^ 4}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [hint] at hmk
      have hc4 : 0 < c ^ 4 := by positivity
      have hc2 : 0 < c ^ 2 := by positivity
      have key : (∫ x, S x ^ 4 ∂π) / c ^ 4 ≤ (M + 3 * v ^ 2) / c ^ 2 := by
        rw [div_le_div_iff₀ hc4 hc2]
        have e1 : c ^ 3 * M ≤ c ^ 4 * M := by
          apply mul_le_mul_of_nonneg_right _ hM
          nlinarith [pow_pos hc0 3]
        have e2 := mul_le_mul_of_nonneg_right h3 hc2.le
        nlinarith [e1, e2]
      have h5 := hmk.trans key
      rw [le_div_iff₀ hc2] at h5
      rw [le_div_iff₀ (by positivity)]
      have : π.real {x | η ^ 4 ≤ (S x / c) ^ 4} * (η ^ 4 * c ^ 2)
          = η ^ 4 * π.real {x | η ^ 4 ≤ (S x / c) ^ 4} * c ^ 2 := by ring
      linarith

variable {f : ℝ → ℝ}

theorem I_deriv_log (hf : IsRegularTarget f) : deriv (fun y => Real.log (f y)) = logD f :=
  funext fun y => (B1_hasDerivAt_logf hf y).deriv

theorem I_Rn_eq (hf : IsRegularTarget f) (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ) :
    Rn f n x - fisherI f = (∑ i ∈ rest n, (logD f (x i) ^ 2 - fisherI f)) / ((n : ℝ) - 1) := by
  have hc := B1_card_rest n (by omega)
  have hpos : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have e : Rn f n x = (1 / ((n : ℝ) - 1)) * ∑ i ∈ rest n, logD f (x i) ^ 2 := by
    simp only [Rn, I_deriv_log hf]; rfl
  rw [e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc]
  field_simp

theorem I_Sn_eq (hf : IsRegularTarget f) (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ) :
    Sn f n x - fisherI f = (∑ i ∈ rest n, (-logD2 f (x i) - fisherI f)) / ((n : ℝ) - 1) := by
  have hc := B1_card_rest n (by omega)
  have hpos : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have e : Sn f n x = (-1 / ((n : ℝ) - 1)) * ∑ i ∈ rest n, logD2 f (x i) := by
    simp only [Sn, I_deriv_log hf]; rfl
  rw [e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, Finset.sum_neg_distrib]
  field_simp

theorem I_pow4_sub (a b : ℝ) : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  have h2 : ((a - b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  nlinarith [h2, h3]

theorem I_union (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (t : ℝ≥0) :
    chainLaw f n {w | ∀ s : ℝ≥0, s ≤ t → Zproc f n l s w ∈ Fn f n}ᶜ
      ≤ ((Nat.floor ((n : ℝ≥0) * t) : ℝ≥0∞) + 1) * target f n (Fn f n)ᶜ := by
  set K := Nat.floor ((n : ℝ≥0) * t)
  have hsub : {w | ∀ s : ℝ≥0, s ≤ t → Zproc f n l s w ∈ Fn f n}ᶜ ⊆
      ⋃ m ∈ Finset.range (K + 1), chain f n l m ⁻¹' (Fn f n)ᶜ := by
    intro w hw
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hw
    obtain ⟨s, hs, hns⟩ := hw
    simp only [mem_iUnion, Finset.mem_range, mem_preimage, mem_compl_iff]
    refine ⟨Nat.floor ((n : ℝ≥0) * s), Nat.lt_succ_of_le (Nat.floor_le_floor (by gcongr)), hns⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑ m ∈ Finset.range (K + 1), chainLaw f n (chain f n l m ⁻¹' (Fn f n)ᶜ) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ Finset.range (K + 1), target f n (Fn f n)ᶜ := by
        gcongr with m hm
        calc _ ≤ (chainLaw f n).map (chain f n l m) (Fn f n)ᶜ :=
              Measure.le_map_apply (A_chain_meas hf n l m).aemeasurable _
          _ = _ := by rw [chain_stat hf n l m]
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem I_lemma21 (hf : IsRegularTarget f) (l : ℝ) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => chainLaw f n {w | ∀ s : ℝ≥0, s ≤ t → Zproc f n l s w ∈ Fn f n})
      atTop (𝓝 1) := by
  have := B1_fLaw_prob hf
  obtain ⟨K, hK0, -, hK2⟩ := B1_logD_lip hf
  have hcL : Continuous (logD f) := (B1_logD_contDiff hf).continuous
  have hc2 : Continuous (logD2 f) := (B1_logD_contDiff hf).continuous_deriv le_rfl
  set gR : ℝ → ℝ := fun y => logD f y ^ 2 - fisherI f with hgR
  set gS : ℝ → ℝ := fun y => -logD2 f y - fisherI f with hgS
  have hgRc : Continuous gR := (hcL.pow 2).sub continuous_const
  have hgRm : Measurable gR := hgRc.measurable
  have hgSm : Measurable gS := (hc2.neg.sub continuous_const).measurable
  have hgR4 : Integrable (fun y => gR y ^ 4) (fLaw f) := by
    rw [B1_integrable_fLaw hf]
    refine Integrable.mono' (((B1_logD_pow_int hf 8 le_rfl).const_mul 8).add
      ((B1_f_integrable hf).const_mul (8 * fisherI f ^ 4)))
      ((B1_f_continuous hf).mul (hgRc.pow 4)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have hfy := hf.pos y
    show ‖f y * (logD f y ^ 2 - fisherI f) ^ 4‖
      ≤ 8 * (f y * |logD f y| ^ 8) + 8 * fisherI f ^ 4 * f y
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have e8 : |logD f y| ^ 8 = (logD f y ^ 2) ^ 4 := by
      rw [Even.pow_abs ⟨4, by norm_num⟩]; ring
    rw [e8]
    have := mul_le_mul_of_nonneg_left (I_pow4_sub (logD f y ^ 2) (fisherI f)) hfy.le
    linarith
  have hL2int : Integrable (fun y => logD f y ^ 2) (fLaw f) := by
    rw [B1_integrable_fLaw hf]
    exact (B1_logD_sq_int hf).congr (ae_of_all _ fun y => mul_comm _ _)
  have hgR0 : ∫ y, gR y ∂(fLaw f) = 0 := by
    simp only [hgR]
    rw [integral_sub hL2int (integrable_const _), B1_integral_fLaw hf]
    have : ∫ y, f y * logD f y ^ 2 = fisherI f := by
      simp only [fisherI, logD]; congr 1; funext y; ring
    rw [this]; simp
  have hgS_bd : ∀ y, |gS y| ≤ K + |fisherI f| := fun y => by
    have h1 := abs_le.mp (hK2 y)
    have h2 := neg_abs_le (fisherI f)
    have h3 := le_abs_self (fisherI f)
    simp only [hgS]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hgS4 : Integrable (fun y => gS y ^ 4) (fLaw f) :=
    Integrable.mono' (integrable_const ((K + |fisherI f|) ^ 4))
      (hgSm.pow_const 4).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgS_bd y) 4)
  have hD2int : Integrable (fun y => -logD2 f y) (fLaw f) :=
    (Integrable.mono' (integrable_const K) hc2.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hK2 y)).neg
  have hgS0 : ∫ y, gS y ∂(fLaw f) = 0 := by
    simp only [hgS]
    rw [integral_sub hD2int (integrable_const _), integral_neg, B1_integral_fLaw hf,
      B1_int_logD2 hf]
    simp
  have mR : 0 ≤ ∫ y, gR y ^ 4 ∂(fLaw f) := integral_nonneg fun y => by positivity
  have mS : 0 ≤ ∫ y, gS y ^ 4 ∂(fLaw f) := integral_nonneg fun y => by positivity
  set CR := ∫ y, gR y ^ 4 ∂(fLaw f) + 3 * (∫ y, gR y ^ 2 ∂(fLaw f)) ^ 2
  set CS := ∫ y, gS y ^ 4 ∂(fLaw f) + 3 * (∫ y, gS y ^ 2 ∂(fLaw f)) ^ 2
  have hCR : 0 ≤ CR := add_nonneg mR (by positivity)
  have hCS : 0 ≤ CS := add_nonneg mS (by positivity)
  have hbound : ∀ n : ℕ, 2 ≤ n →
      target f n (Fn f n)ᶜ ≤ ENNReal.ofReal ((CR + CS) * Real.sqrt n / ((n : ℝ) - 1) ^ 2) := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn1 : (0 : ℝ) < n - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    set η : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 8) with hηdef
    have hη : 0 < η := Real.rpow_pos_of_pos hnpos _
    have hη4 : η ^ 4 = (Real.sqrt n)⁻¹ := by
      rw [hηdef, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_neg hnpos.le]
      norm_num
    have hsub : (Fn f n)ᶜ ⊆ {x | η ≤ |(∑ i ∈ rest n, gR (x i)) / ((n : ℝ) - 1)|} ∪
        {x | η ≤ |(∑ i ∈ rest n, gS (x i)) / ((n : ℝ) - 1)|} := by
      intro x hx
      have hx' : ¬ (|Rn f n x - fisherI f| < η ∧ |Sn f n x - fisherI f| < η) := hx
      rw [not_and_or, not_lt, not_lt, I_Rn_eq hf n hn, I_Sn_eq hf n hn] at hx'
      exact hx'
    have h1 := I_tail (n := n) hgRm hgR4 hgR0 hη hn
    have h2 := I_tail (n := n) hgSm hgS4 hgS0 hη hn
    have hd : 0 < η ^ 4 * ((n : ℝ) - 1) ^ 2 := by positivity
    calc target f n (Fn f n)ᶜ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ENNReal.ofReal ((CR + CS) / (η ^ 4 * ((n : ℝ) - 1) ^ 2)) := by
          rw [← ENNReal.ofReal_add (div_nonneg hCR hd.le) (div_nonneg hCS hd.le), ← add_div]
      _ = _ := by
          rw [hη4]
          have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
          congr 1
          field_simp
  have hb : ∀ n : ℕ, 2 ≤ n →
      chainLaw f n {w | ∀ s : ℝ≥0, s ≤ t → Zproc f n l s w ∈ Fn f n}ᶜ
        ≤ ENNReal.ofReal (4 * (CR + CS) * ((t : ℝ) + 1) / Real.sqrt n) := by
    intro n hn
    refine (I_union hf n l t).trans ?_
    refine (mul_le_mul' le_rfl (hbound n hn)).trans ?_
    have hK : ((Nat.floor ((n : ℝ≥0) * t) : ℝ≥0∞) + 1)
        = ENNReal.ofReal ((Nat.floor ((n : ℝ≥0) * t) : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
    rw [hK, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hKle : (Nat.floor ((n : ℝ≥0) * t) : ℝ) ≤ n * t := by
      have h' := NNReal.coe_le_coe.mpr (Nat.floor_le (by positivity : (0 : ℝ≥0) ≤ (n : ℝ≥0) * t))
      simpa using h'
    have ht : (0 : ℝ) ≤ t := t.2
    have hn1 : (0 : ℝ) < n - 1 := by linarith
    set C := CR + CS
    have hC : 0 ≤ C := add_nonneg hCR hCS
    calc ((Nat.floor ((n : ℝ≥0) * t) : ℝ) + 1) * (C * Real.sqrt n / ((n : ℝ) - 1) ^ 2)
        ≤ ((n : ℝ) * t + 1) * (C * Real.sqrt n / ((n : ℝ) - 1) ^ 2) := by
          gcongr
      _ ≤ 4 * C * ((t : ℝ) + 1) / Real.sqrt n := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hs]
          have k1 : ((n : ℝ) * t + 1) * n ≤ ((t : ℝ) + 1) * n ^ 2 := by nlinarith
          have k2 : (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) - 1) ^ 2 := by nlinarith
          have k3 : ((n : ℝ) * t + 1) * n ≤ 4 * ((t : ℝ) + 1) * ((n : ℝ) - 1) ^ 2 := by
            nlinarith
          calc ((n : ℝ) * t + 1) * (C * Real.sqrt n) * Real.sqrt n
              = C * (((n : ℝ) * t + 1) * (Real.sqrt n * Real.sqrt n)) := by ring
            _ = C * (((n : ℝ) * t + 1) * n) := by rw [hss]
            _ ≤ C * (4 * ((t : ℝ) + 1) * ((n : ℝ) - 1) ^ 2) := mul_le_mul_of_nonneg_left k3 hC
            _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (4 * (CR + CS) * ((t : ℝ) + 1)
      / Real.sqrt n)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => 4 * (CR + CS) * ((t : ℝ) + 1) / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using ENNReal.tendsto_ofReal this
  have hlow : Tendsto (fun n : ℕ => 1 - ENNReal.ofReal (4 * (CR + CS) * ((t : ℝ) + 1)
      / Real.sqrt n)) atTop (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl ENNReal.one_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have := A_chainLaw_prob hf n
    set A := {w | ∀ s : ℝ≥0, s ≤ t → Zproc f n l s w ∈ Fn f n}
    have h1 : 1 ≤ chainLaw f n A + chainLaw f n Aᶜ :=
      calc (1 : ℝ≥0∞) = chainLaw f n univ := measure_univ.symm
        _ = chainLaw f n (A ∪ Aᶜ) := by rw [union_compl_self]
        _ ≤ _ := measure_union_le _ _
    rw [tsub_le_iff_right]
    exact h1.trans (add_le_add le_rfl (hb n hn))
  · exact Eventually.of_forall fun n => by have := A_chainLaw_prob hf n; exact prob_le_one

end Roberts1997.RWM.I

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

theorem solution (f : ℝ → ℝ) (hf : Roberts1997.RWM.IsRegularTarget f) (l : ℝ) (hl : 0 < l)
    (t : ℝ≥0) :
    Tendsto (fun n : ℕ => Roberts1997.RWM.chainLaw f n
      {w | ∀ s : ℝ≥0, s ≤ t → Roberts1997.RWM.Zproc f n l s w ∈ Roberts1997.RWM.Fn f n})
      atTop (𝓝 1) :=
  Roberts1997.RWM.I.I_lemma21 hf l t
