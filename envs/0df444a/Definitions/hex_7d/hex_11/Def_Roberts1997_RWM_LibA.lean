-- Prove2me | Definitions.hex_7d.hex_11.Def_Roberts1997_RWM_LibA
-- name    : Roberts1997_RWM_LibA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:56:31.538376+00:00
-- url     : https://prove2.me/theorems/7d1155da-2f99-5054-92f3-fd855c2db3d5
-- title:
--   Library: stationarity, conditioning and martingale structure of the RWM chain
-- statement:
--   Library of proved facts about the random walk Metropolis chain of Roberts–Gelman–Gilks (1997), used to verify the hypotheses of the Ethier–Kurtz diffusion approximation theorem (Ethier–Kurtz 1986, Chapter 7, Theorem 4.1).
--
--   1. **Stationarity.** For every step $m$, $X^n_m\sim\pi_n$ when $X^n_0\sim\pi_n$; this follows from detailed balance $\pi_n(x)q_n(x,y)\alpha(x,y)=\pi_n(y)q_n(y,x)\alpha(y,x)$ for the symmetric Gaussian proposal.
--   2. **Conditioning on the past.** The innovation of step $m$ is independent of the chain's history up to step $m$, so conditional expectations of functions of $(X^n_m,\text{innovation}_m)$ are integrals against the innovation law.
--   3. **Martingales.** With $B_n(t)=\sum_{m<\lfloor nt\rfloor}\mu_n(X^n_m)$ and $A_n(t)=\sum_{m<\lfloor nt\rfloor}v_n(X^n_m)$, both
--   $$U^n_t-B_n(t)\qquad\text{and}\qquad (U^n_t-B_n(t))^2-A_n(t)$$
--   are martingales for the natural filtration of $(U^n,B_n,A_n)$ under the chain law conditioned on the initial first coordinate lying in a unit cell $[k,k+1)$.
--   4. Measurability and càdlàg paths of $U^n$, $B_n$, $A_n$; monotonicity of $A_n$; positivity and finiteness of the cell masses; the initial law of the conditioned chain.
--
--   These are the structural inputs of the proof of Theorem 1.1. **Formalization Note** The theorems are stated in the namespace `Roberts1997.RWM` (helpers in `Roberts1997.RWM.A`) using the objects of `Roberts1997_RWM_Characteristics`.
-- source:
--   Roberts, Gelman, Gilks (1997), Ann. Appl. Probab. 7(1) 110-120, https://doi.org/10.1214/aoap/1034625254, Section 2 (proof of Theorem 1.1); Ethier-Kurtz (1986) Ch. 7 Thm 4.1

import Definitions.hex_9c.hex_ca.Def_Roberts1997_RWM_Characteristics


namespace Roberts1997.RWM.A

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

end Roberts1997.RWM.A


namespace Roberts1997.RWM.A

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

end Roberts1997.RWM.A


namespace Roberts1997.RWM.A

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

noncomputable def incr (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) (e : Inn n) : ℝ :=
  first (step f n l x e) - first x

theorem incr_meas (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × Inn n => incr f n l p.1 p.2) :=
  ((A_first_meas n).comp (A_step_meas hf n l)).sub ((A_first_meas n).comp measurable_fst)

theorem incr_abs (n : ℕ) (l : ℝ) (x : Fin n → ℝ) (e : Inn n) :
    |incr f n l x e| ≤ Real.sqrt (sigmaSq n l) * |first e.1| := A_step_incr_abs n l x e

theorem first_innov_int (n : ℕ) : Integrable (fun e : Inn n => first e.1) (innovLaw n) :=
  memLp_one_iff_integrable.1 (by simpa using A_first_innov_memLp n 1)

theorem first_innov_sq_int (n : ℕ) : Integrable (fun e : Inn n => first e.1 ^ 2) (innovLaw n) :=
  (A_first_innov_memLp n 2).integrable_sq

theorem first_innov_meas (n : ℕ) : Measurable (fun e : Inn n => first e.1) :=
  (A_first_meas n).comp measurable_fst

theorem incr_int (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    Integrable (incr f n l x) (innovLaw n) :=
  Integrable.mono' ((first_innov_int n).abs.const_mul (Real.sqrt (sigmaSq n l)))
    ((incr_meas hf n l).comp measurable_prodMk_left).aestronglyMeasurable
    (Eventually.of_forall fun e => by
      rw [Real.norm_eq_abs]; exact incr_abs n l x e)

theorem incr_sq_int (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    Integrable (fun e => incr f n l x e ^ 2) (innovLaw n) :=
  Integrable.mono' ((first_innov_sq_int n).const_mul (Real.sqrt (sigmaSq n l) ^ 2))
    (((incr_meas hf n l).comp measurable_prodMk_left).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun e => by
      have h := incr_abs (f := f) n l x e
      rw [Real.norm_eq_abs, abs_pow]
      calc |incr f n l x e| ^ 2 ≤ (Real.sqrt (sigmaSq n l) * |first e.1|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = Real.sqrt (sigmaSq n l) ^ 2 * first e.1 ^ 2 := by
            rw [mul_pow, sq_abs])

noncomputable def C1 (n : ℕ) : ℝ := ∫ e, |first e.1| ∂(innovLaw n)
noncomputable def C2 (n : ℕ) : ℝ := ∫ e, first e.1 ^ 2 ∂(innovLaw n)

theorem C1_nonneg (n : ℕ) : 0 ≤ C1 n := integral_nonneg fun _ => abs_nonneg _
theorem C2_nonneg (n : ℕ) : 0 ≤ C2 n := integral_nonneg fun _ => sq_nonneg _

theorem stepMean_eq (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    stepMean f n l x = ∫ e, incr f n l x e ∂(innovLaw n) := rfl

theorem stepMean_abs (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    |stepMean f n l x| ≤ Real.sqrt (sigmaSq n l) * C1 n := by
  rw [stepMean_eq]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [C1, ← integral_const_mul]
  exact integral_mono (incr_int hf n l x).abs ((first_innov_int n).abs.const_mul _)
    fun e => incr_abs n l x e

theorem stepSq_eq (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    stepSq f n l x = ∫ e, incr f n l x e ^ 2 ∂(innovLaw n) := rfl

theorem stepSq_le (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    stepSq f n l x ≤ Real.sqrt (sigmaSq n l) ^ 2 * C2 n := by
  rw [stepSq_eq, C2, ← integral_const_mul]
  refine integral_mono (incr_sq_int hf n l x) ((first_innov_sq_int n).const_mul _) fun e => ?_
  have h := incr_abs (f := f) n l x e
  calc incr f n l x e ^ 2 = |incr f n l x e| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (sigmaSq n l) * |first e.1|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = Real.sqrt (sigmaSq n l) ^ 2 * first e.1 ^ 2 := by rw [mul_pow, sq_abs]

theorem stepVar_eq (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    ∫ e, (incr f n l x e - stepMean f n l x) ^ 2 ∂(innovLaw n) = stepVar f n l x := by
  have h1 := incr_int hf n l x
  have h2 := incr_sq_int hf n l x
  have e : ∀ e, (incr f n l x e - stepMean f n l x) ^ 2 =
      incr f n l x e ^ 2 - (2 * stepMean f n l x) * incr f n l x e + stepMean f n l x ^ 2 :=
    fun e => by ring
  simp_rw [e]
  have hA : Integrable (fun e => incr f n l x e ^ 2 - 2 * stepMean f n l x * incr f n l x e)
      (innovLaw n) := h2.sub (h1.const_mul _)
  rw [integral_add hA (integrable_const _)]
  rw [integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const, ← stepMean_eq,
    ← stepSq_eq]
  simp only [probReal_univ, one_smul, stepVar, smul_eq_mul, one_mul]
  ring

theorem stepVar_nonneg (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    0 ≤ stepVar f n l x := by
  rw [← stepVar_eq hf]; exact integral_nonneg fun _ => sq_nonneg _

theorem stepVar_le (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    stepVar f n l x ≤ Real.sqrt (sigmaSq n l) ^ 2 * C2 n := by
  have := stepSq_le hf n l x
  unfold stepVar; nlinarith [sq_nonneg (stepMean f n l x)]

theorem stepMean_meas' (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    Measurable (stepMean f n l) :=
  (incr_meas hf n l).stronglyMeasurable.integral_prod_right'.measurable

theorem stepSq_meas (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    Measurable (stepSq f n l) :=
  ((incr_meas hf n l).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem stepVar_meas' (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    Measurable (stepVar f n l) :=
  (stepSq_meas hf n l).sub ((stepMean_meas' hf n l).pow_const 2)

end Roberts1997.RWM.A


namespace Roberts1997.RWM.A

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

noncomputable def G (n : ℕ) (m : ℕ) : MeasurableSpace (Omega n) :=
  MeasurableSpace.comap (trunc m) inferInstance

theorem G_le (n m : ℕ) : G n m ≤ (inferInstance : MeasurableSpace (Omega n)) :=
  (trunc_meas m).comap_le

theorem G_mono (n : ℕ) {i m : ℕ} (h : i ≤ m) : G n i ≤ G n m := by
  unfold G
  have : (trunc (n := n) i) = trunc i ∘ trunc m := by funext ω; exact (trunc_trunc h ω).symm
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (trunc_meas i).comap_le

theorem trunc_measG (n m : ℕ) : Measurable[G n m] (trunc (n := n) m) :=
  Measurable.of_comap_le le_rfl

theorem measG_of {β : Type*} [MeasurableSpace β] (n m : ℕ) (F : Omega n → β) (hF : Measurable F)
    (hFt : ∀ ω, F (trunc m ω) = F ω) : Measurable[G n m] F := by
  have : F = F ∘ trunc m := by funext ω; exact (hFt ω).symm
  rw [this]; exact hF.comp (trunc_measG n m)

theorem chain_measG (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) {j m : ℕ} (hj : j ≤ m) :
    Measurable[G n m] (chain f n l j) :=
  measG_of n m _ (A_chain_meas hf n l j) fun ω => chain_trunc n l hj ω

theorem map_innov (hf : IsRegularTarget f) (n m : ℕ) :
    (chainLaw f n).map (fun ω => ω.2 m) = innovLaw n := by
  have := A_target_prob hf n
  have h : (fun ω : Omega n => ω.2 m) = (fun s : ℕ → Inn n => s m) ∘ Prod.snd := rfl
  unfold chainLaw
  rw [h, ← Measure.map_map (measurable_pi_apply m) measurable_snd, Measure.map_snd_prod]
  simp [Measure.infinitePi_map_eval]

theorem innov_mp (hf : IsRegularTarget f) (n m : ℕ) :
    MeasurePreserving (fun ω : Omega n => ω.2 m) (chainLaw f n) (innovLaw n) :=
  ⟨(measurable_pi_apply m).comp measurable_snd, map_innov hf n m⟩

theorem incr_zero (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (m : ℕ) (A' : Set (Omega n))
    (hA' : MeasurableSet A') (Y : Omega n → ℝ) (hYm : Measurable Y)
    (hYt : ∀ ω, Y (trunc m ω) = Y ω) (hY : MemLp Y 2 (chainLaw f n))
    (Φ : (Fin n → ℝ) → Inn n → ℝ) (hΦ : Measurable (fun p : (Fin n → ℝ) × Inn n => Φ p.1 p.2))
    (hΦ0 : ∀ x, ∫ e, Φ x e ∂(innovLaw n) = 0) (C : ℝ)
    (hΦb : ∀ x e, |Φ x e| ≤ C * (1 + first e.1 ^ 2)) :
    ∫ ω, A'.indicator 1 (trunc m ω) * Y ω * Φ (chain f n l m ω) (ω.2 m) ∂(chainLaw f n) = 0 := by
  have := A_chainLaw_prob hf n
  set F : Omega n × Inn n → ℝ := fun q => A'.indicator 1 q.1 * Y q.1 * Φ (chain f n l m q.1) q.2
  have hFm : Measurable F :=
    (((measurable_one.indicator hA').comp measurable_fst).mul (hYm.comp measurable_fst)).mul
      (hΦ.comp (((A_chain_meas hf n l m).comp measurable_fst).prodMk measurable_snd))
  have hFeq : ∀ ω, F (trunc m ω, ω.2 m) =
      A'.indicator 1 (trunc m ω) * Y ω * Φ (chain f n l m ω) (ω.2 m) := by
    intro ω; simp only [F, hYt, chain_trunc n l (le_refl m)]

  have hg2 : MemLp (fun ω : Omega n => first (ω.2 m).1 ^ 2) 2 (chainLaw f n) := by
    have h4 : MemLp (fun ω : Omega n => first (ω.2 m).1) ((4 : ℕ) : ℝ≥0∞) (chainLaw f n) := by
      have := (A_first_innov_memLp n 4).comp_measurePreserving (innov_mp hf n m)
      exact_mod_cast this
    have hi := h4.integrable_norm_pow (by norm_num)
    refine (memLp_two_iff_integrable_sq ?_).2 ?_
    · exact ((((A_first_meas n).comp measurable_fst).comp ((measurable_pi_apply m).comp
        measurable_snd)).pow_const 2).aestronglyMeasurable
    · refine hi.congr (Eventually.of_forall fun ω => ?_)
      simp only [Real.norm_eq_abs]
      rw [← sq_abs (first (ω.2 m).1)]; ring
  have hg : MemLp (fun ω : Omega n => 1 + first (ω.2 m).1 ^ 2) 2 (chainLaw f n) :=
    (memLp_const (1 : ℝ)).add hg2
  have hint : Integrable (fun ω => F (trunc m ω, ω.2 m)) (chainLaw f n) := by
    simp_rw [hFeq]
    have hYg : Integrable (fun ω => Y ω * (1 + first (ω.2 m).1 ^ 2)) (chainLaw f n) :=
      hY.integrable_mul hg
    refine Integrable.mono' (hYg.abs.const_mul |C|) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (hFm.comp ((trunc_meas m).prodMk ((measurable_pi_apply m).comp
        measurable_snd))).aestronglyMeasurable.congr (Eventually.of_forall hFeq)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |A'.indicator (1 : Omega n → ℝ) (trunc m ω)| ≤ 1 := by
        by_cases h : trunc m ω ∈ A' <;> simp [h]
      have h2 := hΦb (chain f n l m ω) (ω.2 m)
      have h3 : |C * (1 + first (ω.2 m).1 ^ 2)| = |C| * (1 + first (ω.2 m).1 ^ 2) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 + first (ω.2 m).1 ^ 2)]
      calc |A'.indicator 1 (trunc m ω)| * |Y ω| * |Φ (chain f n l m ω) (ω.2 m)|
          ≤ 1 * |Y ω| * (|C| * (1 + first (ω.2 m).1 ^ 2)) := by
            gcongr
            exact h2.trans (le_abs_self _) |>.trans_eq h3
        _ = |C| * |Y ω * (1 + first (ω.2 m).1 ^ 2)| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 + first (ω.2 m).1 ^ 2)]; ring
  have := cond_integral hf n m F hFm hint
  simp_rw [hFeq] at this
  rw [this]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
  simp only [F, Pi.zero_apply]
  rw [integral_const_mul, hΦ0, mul_zero]

theorem mart_of_disc {Ω : Type*} [mΩ : MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (ℱ : Filtration ℝ≥0 mΩ) (Gm : ℕ → MeasurableSpace Ω) (N : ℕ) (hGmono : Monotone Gm)
    (hℱG : ∀ s, ℱ s ≤ Gm (Nat.floor ((N : ℝ≥0) * s))) (Z : ℕ → Ω → ℝ) (Mc : ℝ≥0 → Ω → ℝ)
    (hMc : ∀ t, Mc t = Z (Nat.floor ((N : ℝ≥0) * t))) (hint : ∀ j, Integrable (Z j) Q)
    (had : ∀ t, StronglyMeasurable[ℱ t] (Mc t))
    (hinc : ∀ j A, MeasurableSet[Gm j] A → ∫ ω in A, Z (j + 1) ω ∂Q = ∫ ω in A, Z j ω ∂Q) :
    Martingale Mc ℱ Q := by
  have hint' : ∀ t, Integrable (Mc t) Q := fun t => by rw [hMc]; exact hint _
  refine ⟨had, fun s t hst => ?_⟩
  have key : ∀ A, MeasurableSet[ℱ s] A → ∫ ω in A, Mc s ω ∂Q = ∫ ω in A, Mc t ω ∂Q := by
    intro A hA
    rw [hMc, hMc]
    set i := Nat.floor ((N : ℝ≥0) * s)
    have hle : i ≤ Nat.floor ((N : ℝ≥0) * t) := Nat.floor_mono (mul_le_mul_of_nonneg_left hst (by positivity))
    obtain ⟨d, hd⟩ : ∃ d, Nat.floor ((N : ℝ≥0) * t) = i + d := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
    rw [hd]
    clear hd hle
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← add_assoc, hinc (i + d) A (hGmono (Nat.le_add_right i d) _ (hℱG s _ hA)), ih]
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint' t)
    (fun A _ _ => (hint' s).integrableOn) (fun A hA _ => key A hA)
    (had s).aestronglyMeasurable).symm

noncomputable def Ud (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (m : ℕ) (ω : Omega n) : ℝ := first (chain f n l m ω)
noncomputable def Bd (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (m : ℕ) (ω : Omega n) : ℝ :=
  ∑ j ∈ Finset.range m, stepMean f n l (chain f n l j ω)
noncomputable def Ad (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (m : ℕ) (ω : Omega n) : ℝ :=
  ∑ j ∈ Finset.range m, stepVar f n l (chain f n l j ω)
noncomputable def Md (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (m : ℕ) (ω : Omega n) : ℝ :=
  Ud f n l m ω - Bd f n l m ω
noncomputable def M2d (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (m : ℕ) (ω : Omega n) : ℝ :=
  Md f n l m ω ^ 2 - Ad f n l m ω

def Sk (n : ℕ) (k : ℤ) : Set (Omega n) := {ω | first ω.1 ∈ cell k}

theorem Sk_meas (n : ℕ) (k : ℤ) : MeasurableSet (Sk n k) :=
  ((A_first_meas n).comp measurable_fst) measurableSet_Ico

theorem Sk_trunc (n : ℕ) (k : ℤ) (m : ℕ) (ω : Omega n) : (trunc m ω ∈ Sk n k) ↔ ω ∈ Sk n k :=
  Iff.rfl

theorem Ud_meas (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (m : ℕ) : Measurable (Ud f n l m) :=
  (A_first_meas n).comp (A_chain_meas hf n l m)
theorem Bd_meas (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (m : ℕ) : Measurable (Bd f n l m) :=
  Finset.measurable_sum _ fun j _ => (stepMean_meas' hf n l).comp (A_chain_meas hf n l j)
theorem Ad_meas (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (m : ℕ) : Measurable (Ad f n l m) :=
  Finset.measurable_sum _ fun j _ => (stepVar_meas' hf n l).comp (A_chain_meas hf n l j)
theorem Md_meas (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (m : ℕ) : Measurable (Md f n l m) :=
  (Ud_meas hf n l m).sub (Bd_meas hf n l m)

theorem Ud_measG (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) {j m : ℕ} (h : j ≤ m) :
    Measurable[G n m] (Ud f n l j) := (A_first_meas n).comp (chain_measG hf n l h)
theorem Bd_measG (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) {j m : ℕ} (h : j ≤ m) :
    Measurable[G n m] (Bd f n l j) :=
  Finset.measurable_sum _ fun i hi => (stepMean_meas' hf n l).comp
    (chain_measG hf n l ((Finset.mem_range.1 hi).le.trans h))
theorem Ad_measG (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) {j m : ℕ} (h : j ≤ m) :
    Measurable[G n m] (Ad f n l j) :=
  Finset.measurable_sum _ fun i hi => (stepVar_meas' hf n l).comp
    (chain_measG hf n l ((Finset.mem_range.1 hi).le.trans h))

theorem Md_trunc (n : ℕ) (l : ℝ) {j m : ℕ} (h : j ≤ m) (ω : Omega n) :
    Md f n l j (trunc m ω) = Md f n l j ω := by
  unfold Md Ud Bd
  rw [chain_trunc n l h]
  congr 1
  exact Finset.sum_congr rfl fun i hi =>
    by rw [chain_trunc n l ((Finset.mem_range.1 hi).le.trans h)]

theorem Md_succ (n : ℕ) (l : ℝ) (j : ℕ) (ω : Omega n) :
    Md f n l (j + 1) ω - Md f n l j ω =
      incr f n l (chain f n l j ω) (ω.2 j) - stepMean f n l (chain f n l j ω) := by
  unfold Md Ud Bd incr
  rw [Finset.sum_range_succ, A_chain_succ]; ring

theorem SUd_memLp (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (k : ℤ) (m : ℕ) :
    MemLp ((Sk n k).indicator (Ud f n l m)) 2 (chainLaw f n) := by
  have := A_chainLaw_prob hf n
  induction m with
  | zero =>
    refine memLp_of_bounded (a := -(|(k:ℝ)| + 1)) (b := |(k:ℝ)| + 1)
      (Eventually.of_forall fun ω => ?_)
      ((Ud_meas hf n l 0).indicator (Sk_meas n k)).aestronglyMeasurable 2
    by_cases h : ω ∈ Sk n k
    · rw [indicator_of_mem h]
      have h' : first ω.1 ∈ cell k := h
      simp only [cell, mem_Ico] at h'
      have : Ud f n l 0 ω = first ω.1 := rfl
      rw [this]
      constructor <;> cases abs_cases (k:ℝ) <;> linarith
    · rw [indicator_of_notMem h]; constructor <;> linarith [abs_nonneg (k:ℝ)]
  | succ m ih =>
    have hsplit : (Sk n k).indicator (Ud f n l (m + 1)) = (Sk n k).indicator (Ud f n l m) +
        (Sk n k).indicator (fun ω => incr f n l (chain f n l m ω) (ω.2 m)) := by
      rw [← indicator_add']; congr 1; funext ω
      simp only [Pi.add_apply, Ud, incr, A_chain_succ]; ring
    rw [hsplit]
    refine ih.add ?_
    have hg := ((A_first_innov_memLp n 2).comp_measurePreserving (innov_mp hf n m)).const_mul
      (Real.sqrt (sigmaSq n l))
    refine hg.of_le ((((incr_meas hf n l).comp ((A_chain_meas hf n l m).prodMk
      ((measurable_pi_apply m).comp measurable_snd))).indicator
      (Sk_meas n k)).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases h : ω ∈ Sk n k
    · rw [indicator_of_mem h, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact incr_abs n l _ _
    · rw [indicator_of_notMem h, abs_zero]; positivity

theorem Bd_bound (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (m : ℕ) (ω : Omega n) :
    |Bd f n l m ω| ≤ m * (Real.sqrt (sigmaSq n l) * C1 n) := by
  unfold Bd
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => stepMean_abs hf n l _).trans ?_
  simp

theorem Ad_bound (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (m : ℕ) (ω : Omega n) :
    0 ≤ Ad f n l m ω ∧ Ad f n l m ω ≤ m * (Real.sqrt (sigmaSq n l) ^ 2 * C2 n) := by
  unfold Ad
  constructor
  · exact Finset.sum_nonneg fun j _ => stepVar_nonneg hf n l _
  · refine (Finset.sum_le_sum fun j _ => stepVar_le hf n l _).trans ?_
    simp

theorem SMd_memLp (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (k : ℤ) (m : ℕ) :
    MemLp ((Sk n k).indicator (Md f n l m)) 2 (chainLaw f n) := by
  have := A_chainLaw_prob hf n
  have hB : MemLp ((Sk n k).indicator (Bd f n l m)) 2 (chainLaw f n) := by
    refine memLp_of_bounded (a := -(m * (Real.sqrt (sigmaSq n l) * C1 n)))
      (b := m * (Real.sqrt (sigmaSq n l) * C1 n)) (Eventually.of_forall fun ω => ?_)
      ((Bd_meas hf n l m).indicator (Sk_meas n k)).aestronglyMeasurable 2
    have h1 := Bd_bound hf n l m ω
    have h0 : 0 ≤ (m : ℝ) * (Real.sqrt (sigmaSq n l) * C1 n) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (C1_nonneg n))
    by_cases h : ω ∈ Sk n k
    · rw [indicator_of_mem h]; constructor <;> cases abs_cases (Bd f n l m ω) <;> linarith
    · rw [indicator_of_notMem h]; constructor <;> linarith
  have : (Sk n k).indicator (Md f n l m) =
      (Sk n k).indicator (Ud f n l m) - (Sk n k).indicator (Bd f n l m) := by
    rw [← indicator_sub']; rfl
  rw [this]; exact (SUd_memLp hf n l k m).sub hB

end Roberts1997.RWM.A


namespace Roberts1997.RWM.A

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

theorem cell_meas (k : ℤ) : MeasurableSet (cell k) := by unfold cell; exact measurableSet_Ico

theorem fLaw_prob (hf : IsRegularTarget f) : IsProbabilityMeasure (fLaw f) := by
  constructor
  unfold fLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (A_f_integrable hf)
      (Eventually.of_forall fun y => (hf.pos y).le), hf.integral_eq_one, ENNReal.ofReal_one]

theorem cellMass_pos' (hf : IsRegularTarget f) (k : ℤ) : 0 < cellMass f k := by
  unfold cellMass fLaw
  refine pos_iff_ne_zero.2 fun h => ?_
  have hm : AEMeasurable (fun y => ENNReal.ofReal (f y)) volume :=
    (ENNReal.measurable_ofReal.comp (A_f_meas hf)).aemeasurable
  rw [withDensity_apply_eq_zero' hm] at h
  have : {x : ℝ | ENNReal.ofReal (f x) ≠ 0} ∩ cell k = cell k := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le, hf.pos x,
      true_and]
  rw [this, cell, Real.volume_Ico] at h
  simp at h

theorem cellMass_lt_top' (hf : IsRegularTarget f) (k : ℤ) : cellMass f k < ∞ := by
  have := fLaw_prob hf
  exact measure_lt_top _ _

theorem first_eq_eval {n : ℕ} (h : 0 < n) :
    (fun x : Fin n → ℝ => first x) = fun x => x ⟨0, h⟩ := by
  funext x; simp [first, h]

theorem target_map_first (hf : IsRegularTarget f) {n : ℕ} (h : 0 < n) :
    (target f n).map (fun x => first x) = fLaw f := by
  have := fLaw_prob hf
  rw [first_eq_eval h]
  show (Measure.pi fun _ : Fin n => fLaw f).map _ = fLaw f
  exact (measurePreserving_eval (fun _ : Fin n => fLaw f) ⟨0, h⟩).map_eq

theorem chainLaw_map_first (hf : IsRegularTarget f) {n : ℕ} (h : 0 < n) :
    (chainLaw f n).map (fun ω => first ω.1) = fLaw f := by
  have := A_target_prob hf n
  have h1 : (fun ω : Omega n => first ω.1) = (fun x => first x) ∘ Prod.fst := rfl
  rw [h1, ← Measure.map_map (A_first_meas n) measurable_fst]
  unfold chainLaw
  rw [Measure.map_fst_prod]
  simp [target_map_first hf h]

theorem chainLaw_S (hf : IsRegularTarget f) {n : ℕ} (h : 0 < n) (k : ℤ) :
    chainLaw f n {ω | first ω.1 ∈ cell k} = cellMass f k := by
  have : {ω : Omega n | first ω.1 ∈ cell k} = (fun ω : Omega n => first ω.1) ⁻¹' cell k := rfl
  have hg : Measurable (fun ω : Omega n => first ω.1) := (A_first_meas n).comp measurable_fst
  rw [this, ← Measure.map_apply hg (cell_meas k), chainLaw_map_first hf h]
  rfl

theorem condLaw_prob (hf : IsRegularTarget f) {n : ℕ} (h : 0 < n) (k : ℤ) :
    IsProbabilityMeasure (condLaw f n k) := by
  constructor
  unfold condLaw
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    chainLaw_S hf h, smul_eq_mul,
    ENNReal.inv_mul_cancel (cellMass_pos' hf k).ne' (cellMass_lt_top' hf k).ne]

theorem toE1_cont : Continuous toE1 := by
  unfold toE1
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)

theorem toE1_meas : Measurable toE1 := toE1_cont.measurable

@[simp] theorem toE1_apply (x : ℝ) (i : Fin 1) : toE1 x i = x := rfl

theorem Xc_zero (N : ℕ) (l : ℝ) :
    Xc f N l 0 = toE1 ∘ (fun ω : Omega N => first ω.1) := by
  funext ω; simp [Xc, Upath, Zproc, chain]

theorem Xc_zero_law' (hf : IsRegularTarget f) (N : ℕ) (h : 0 < N) (l : ℝ) (k : ℤ) :
    Measure.map (Xc f N l 0) (condLaw f N k) = Measure.map toE1 (condInit f k) := by
  rw [Xc_zero]
  unfold condLaw condInit
  have hS : {ω : Omega N | first ω.1 ∈ cell k} = (fun ω : Omega N => first ω.1) ⁻¹' cell k := rfl
  have hg : Measurable (fun ω : Omega N => first ω.1) := (A_first_meas N).comp measurable_fst
  rw [Measure.map_smul, Measure.map_smul, hS,
    ← Measure.map_map toE1_meas hg, ← Measure.restrict_map hg (cell_meas k),
    chainLaw_map_first hf h]

theorem cadlag_floor {Ω E : Type*} [TopologicalSpace E] (N : ℕ) (g : ℕ → Ω → E) :
    EthierKurtz.HasCadlagPaths (fun t ω => g (Nat.floor ((N : ℝ≥0) * t)) ω) := by
  intro ω
  constructor
  · intro t
    have hev : ∀ᶠ s in 𝓝[≥] t, Nat.floor ((N : ℝ≥0) * s) = Nat.floor ((N : ℝ≥0) * t) := by
      have hlt : (N : ℝ≥0) * t < Nat.floor ((N : ℝ≥0) * t) + 1 := Nat.lt_floor_add_one _
      have h1 : ∀ᶠ s in 𝓝 t, (N : ℝ≥0) * s < Nat.floor ((N : ℝ≥0) * t) + 1 :=
        ((continuous_const.mul continuous_id).tendsto t).eventually (eventually_lt_nhds hlt)
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hts
      apply le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.floor_lt (by positivity)).2 (by exact_mod_cast hs))
      · exact Nat.floor_mono (mul_le_mul_of_nonneg_left hts (by positivity))
    exact tendsto_const_nhds.congr' (hev.mono fun s hs => by dsimp only; rw [hs])
  · intro t ht
    by_cases hN : N = 0
    · refine ⟨g 0 ω, ?_⟩
      subst hN
      simp only [Nat.cast_zero, zero_mul, Nat.floor_zero]
      exact tendsto_const_nhds
    · have hNpos : (0 : ℝ≥0) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
      set c := Nat.ceil ((N : ℝ≥0) * t) with hc
      have hNt : 0 < (N : ℝ≥0) * t := mul_pos hNpos ht
      have hc1 : 1 ≤ c := Nat.ceil_pos.2 hNt
      refine ⟨g (c - 1) ω, ?_⟩
      have hlt : ((c - 1 : ℕ) : ℝ≥0) < (N : ℝ≥0) * t := by
        have h1 : (c : ℝ≥0) < (N : ℝ≥0) * t + 1 := Nat.ceil_lt_add_one hNt.le
        have h2 : ((c - 1 : ℕ) : ℝ≥0) + 1 = c := by
          rw [← Nat.cast_one (R := ℝ≥0), ← Nat.cast_add, Nat.sub_add_cancel hc1]
        rw [← h2] at h1
        exact lt_of_add_lt_add_right h1
      have h1 : ∀ᶠ s in 𝓝 t, ((c - 1 : ℕ) : ℝ≥0) < (N : ℝ≥0) * s :=
        ((continuous_const.mul continuous_id).tendsto t).eventually (eventually_gt_nhds hlt)
      have hev : ∀ᶠ s in 𝓝[<] t, Nat.floor ((N : ℝ≥0) * s) = c - 1 := by
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hst
        apply le_antisymm
        · have h3 : (N : ℝ≥0) * s < c :=
            (mul_lt_mul_of_pos_left hst hNpos).trans_le (Nat.le_ceil _)
          have := (Nat.floor_lt (by positivity)).2 h3
          omega
        · exact Nat.le_floor hs.le
      exact tendsto_const_nhds.congr' (hev.mono fun s hs => by dsimp only; rw [hs])

theorem Ac_entry (N : ℕ) (l : ℝ) (t : ℝ≥0) (w : Omega N) (i j : Fin 1) :
    Ac f N l t w i j = Ad f N l (Nat.floor ((N : ℝ≥0) * t)) w := rfl

theorem Bc_entry (N : ℕ) (l : ℝ) (t : ℝ≥0) (w : Omega N) (i : Fin 1) :
    Bc f N l t w i = Bd f N l (Nat.floor ((N : ℝ≥0) * t)) w := rfl

theorem Xc_entry (N : ℕ) (l : ℝ) (t : ℝ≥0) (w : Omega N) (i : Fin 1) :
    Xc f N l t w i = Ud f N l (Nat.floor ((N : ℝ≥0) * t)) w := rfl

theorem Xc_eq (N : ℕ) (l : ℝ) (t : ℝ≥0) :
    Xc f N l t = toE1 ∘ Ud f N l (Nat.floor ((N : ℝ≥0) * t)) := rfl

theorem Bc_eq (N : ℕ) (l : ℝ) (t : ℝ≥0) :
    Bc f N l t = toE1 ∘ Bd f N l (Nat.floor ((N : ℝ≥0) * t)) := rfl

theorem Ac_inc' (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (w : Omega N) (s t : ℝ≥0)
    (hst : s ≤ t) : (Ac f N l t w - Ac f N l s w).PosSemidef := by
  have hD : 0 ≤ Ad f N l (Nat.floor ((N : ℝ≥0) * t)) w - Ad f N l (Nat.floor ((N : ℝ≥0) * s)) w := by
    rw [sub_nonneg]
    unfold Ad
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.floor_mono (mul_le_mul_of_nonneg_left hst (by positivity))))
      fun j _ _ => stepVar_nonneg hf N l _
  have : Ac f N l t w - Ac f N l s w = Matrix.diagonal (fun _ => Ad f N l
      (Nat.floor ((N : ℝ≥0) * t)) w - Ad f N l (Nat.floor ((N : ℝ≥0) * s)) w) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Ac_entry]
  rw [this, Matrix.posSemidef_diagonal_iff]
  exact fun _ => hD

end Roberts1997.RWM.A


namespace Roberts1997.RWM.A

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

theorem incr_integrable (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (m : ℕ) (A' : Set (Omega n))
    (hA' : MeasurableSet A') (Y : Omega n → ℝ) (hYm : Measurable Y)
    (hY : MemLp Y 2 (chainLaw f n))
    (Φ : (Fin n → ℝ) → Inn n → ℝ) (hΦ : Measurable (fun p : (Fin n → ℝ) × Inn n => Φ p.1 p.2))
    (C : ℝ) (hΦb : ∀ x e, |Φ x e| ≤ C * (1 + first e.1 ^ 2)) :
    Integrable (fun ω => A'.indicator 1 (trunc m ω) * Y ω * Φ (chain f n l m ω) (ω.2 m))
      (chainLaw f n) := by
  have := A_chainLaw_prob hf n
  have hg2 : MemLp (fun ω : Omega n => first (ω.2 m).1 ^ 2) 2 (chainLaw f n) := by
    have h4 : MemLp (fun ω : Omega n => first (ω.2 m).1) ((4 : ℕ) : ℝ≥0∞) (chainLaw f n) := by
      have := (A_first_innov_memLp n 4).comp_measurePreserving (innov_mp hf n m)
      exact_mod_cast this
    have hi := h4.integrable_norm_pow (by norm_num)
    refine (memLp_two_iff_integrable_sq ?_).2 ?_
    · exact ((((A_first_meas n).comp measurable_fst).comp ((measurable_pi_apply m).comp
        measurable_snd)).pow_const 2).aestronglyMeasurable
    · refine hi.congr (Eventually.of_forall fun ω => ?_)
      simp only [Real.norm_eq_abs]
      rw [← sq_abs (first (ω.2 m).1)]; ring
  have hg : MemLp (fun ω : Omega n => 1 + first (ω.2 m).1 ^ 2) 2 (chainLaw f n) :=
    (memLp_const (1 : ℝ)).add hg2
  have hYg : Integrable (fun ω => Y ω * (1 + first (ω.2 m).1 ^ 2)) (chainLaw f n) :=
    hY.integrable_mul hg
  have hmeas : Measurable (fun ω : Omega n =>
      A'.indicator 1 (trunc m ω) * Y ω * Φ (chain f n l m ω) (ω.2 m)) :=
    (((measurable_one.indicator hA').comp (trunc_meas m)).mul hYm).mul
      (hΦ.comp ((A_chain_meas hf n l m).prodMk ((measurable_pi_apply m).comp measurable_snd)))
  refine Integrable.mono' (hYg.abs.const_mul |C|) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h2 := hΦb (chain f n l m ω) (ω.2 m)
  have h3 : |C * (1 + first (ω.2 m).1 ^ 2)| = |C| * (1 + first (ω.2 m).1 ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 + first (ω.2 m).1 ^ 2)]
  have h1 : |A'.indicator (1 : Omega n → ℝ) (trunc m ω)| ≤ 1 := by
    by_cases h : trunc m ω ∈ A' <;> simp [h]
  calc |A'.indicator 1 (trunc m ω)| * |Y ω| * |Φ (chain f n l m ω) (ω.2 m)|
      ≤ 1 * |Y ω| * (|C| * (1 + first (ω.2 m).1 ^ 2)) := by
        gcongr
        exact h2.trans (le_abs_self _) |>.trans_eq h3
    _ = |C| * |Y ω * (1 + first (ω.2 m).1 ^ 2)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 + first (ω.2 m).1 ^ 2)]; ring

noncomputable def Phi1 (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) (e : Inn n) : ℝ :=
  incr f n l x e - stepMean f n l x

noncomputable def Phi2 (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) (e : Inn n) : ℝ :=
  (incr f n l x e - stepMean f n l x) ^ 2 - stepVar f n l x

theorem Phi1_meas (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × Inn n => Phi1 f n l p.1 p.2) :=
  (incr_meas hf n l).sub ((stepMean_meas' hf n l).comp measurable_fst)

theorem Phi2_meas (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × Inn n => Phi2 f n l p.1 p.2) :=
  (((incr_meas hf n l).sub ((stepMean_meas' hf n l).comp measurable_fst)).pow_const 2).sub
    ((stepVar_meas' hf n l).comp measurable_fst)

theorem Phi1_zero (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    ∫ e, Phi1 f n l x e ∂(innovLaw n) = 0 := by
  unfold Phi1
  rw [integral_sub (incr_int hf n l x) (integrable_const _), integral_const, ← stepMean_eq]
  simp

theorem Phi2_zero (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    ∫ e, Phi2 f n l x e ∂(innovLaw n) = 0 := by
  unfold Phi2
  have hA : Integrable (fun e => incr f n l x e ^ 2 - 2 * stepMean f n l x * incr f n l x e)
      (innovLaw n) := (incr_sq_int hf n l x).sub ((incr_int hf n l x).const_mul _)
  have hB : Integrable (fun e => (incr f n l x e - stepMean f n l x) ^ 2) (innovLaw n) := by
    refine (hA.add (integrable_const (stepMean f n l x ^ 2))).congr
      (Eventually.of_forall fun e => ?_)
    simp only [Pi.add_apply]; ring
  rw [integral_sub hB (integrable_const _), integral_const, stepVar_eq hf]
  simp

theorem abs_le_one_add_sq (y : ℝ) : |y| ≤ 1 + y ^ 2 := by
  nlinarith [abs_nonneg y, sq_abs y, sq_nonneg (|y| - 1)]

theorem Phi1_bound (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) (e : Inn n) :
    |Phi1 f n l x e| ≤ (Real.sqrt (sigmaSq n l) * (1 + C1 n)) * (1 + first e.1 ^ 2) := by
  unfold Phi1
  have h1 := incr_abs (f := f) n l x e
  have h2 := stepMean_abs hf n l x
  have h3 := abs_le_one_add_sq (first e.1)
  have ha := Real.sqrt_nonneg (sigmaSq n l)
  have hc := C1_nonneg n
  have hy : 0 ≤ first e.1 ^ 2 := sq_nonneg _
  calc |incr f n l x e - stepMean f n l x| ≤ |incr f n l x e| + |stepMean f n l x| :=
        abs_sub _ _
    _ ≤ Real.sqrt (sigmaSq n l) * |first e.1| + Real.sqrt (sigmaSq n l) * C1 n := add_le_add h1 h2
    _ ≤ Real.sqrt (sigmaSq n l) * (1 + first e.1 ^ 2) +
        Real.sqrt (sigmaSq n l) * C1 n * (1 + first e.1 ^ 2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left h3 ha)
          (le_mul_of_one_le_right (mul_nonneg ha hc) (by linarith))
    _ = _ := by ring

theorem Phi2_bound (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) (e : Inn n) :
    |Phi2 f n l x e| ≤ (2 * Real.sqrt (sigmaSq n l) ^ 2 * (1 + C1 n ^ 2) +
      Real.sqrt (sigmaSq n l) ^ 2 * C2 n) * (1 + first e.1 ^ 2) := by
  unfold Phi2
  set a := Real.sqrt (sigmaSq n l)
  have h1 := incr_abs (f := f) n l x e
  have h2 := stepMean_abs hf n l x
  have hV0 := stepVar_nonneg hf n l x
  have hV1 := stepVar_le hf n l x
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hc := C1_nonneg n
  have hc2 := C2_nonneg n
  have hy : 0 ≤ first e.1 ^ 2 := sq_nonneg _
  have hi2 : incr f n l x e ^ 2 ≤ a ^ 2 * first e.1 ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, sq_abs] at this; exact this
  have hm2 : stepMean f n l x ^ 2 ≤ a ^ 2 * C1 n ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow] at this; exact this
  have hsq : (incr f n l x e - stepMean f n l x) ^ 2 ≤
      2 * incr f n l x e ^ 2 + 2 * stepMean f n l x ^ 2 := by
    nlinarith [sq_nonneg (incr f n l x e + stepMean f n l x)]
  have hab : |(incr f n l x e - stepMean f n l x) ^ 2 - stepVar f n l x| ≤
      (incr f n l x e - stepMean f n l x) ^ 2 + stepVar f n l x := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (incr f n l x e - stepMean f n l x)]
  refine hab.trans ?_
  have hA2 : 0 ≤ a ^ 2 := sq_nonneg a
  nlinarith [mul_nonneg hA2 hy, mul_nonneg (mul_nonneg hA2 (sq_nonneg (C1 n))) hy,
    mul_nonneg (mul_nonneg hA2 hc2) hy]

theorem condLaw_setIntegral (N : ℕ) (k : ℤ) (A : Set (Omega N)) (hA : MeasurableSet A)
    (g : Omega N → ℝ) :
    ∫ ω in A, g ω ∂(condLaw f N k) =
      ((cellMass f k)⁻¹).toReal * ∫ ω in A ∩ Sk N k, g ω ∂(chainLaw f N) := by
  unfold condLaw
  rw [Measure.restrict_smul, integral_smul_measure, Measure.restrict_restrict hA, smul_eq_mul]
  rfl

theorem integrable_cond (hf : IsRegularTarget f) (N : ℕ) (k : ℤ) (g : Omega N → ℝ)
    (h : Integrable ((Sk N k).indicator g) (chainLaw f N)) : Integrable g (condLaw f N k) := by
  unfold condLaw
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (cellMass_pos' hf k).ne')
  exact (integrable_indicator_iff (Sk_meas N k)).1 h

theorem SMd_int (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (k : ℤ) (j : ℕ) :
    Integrable ((Sk N k).indicator (Md f N l j)) (chainLaw f N) := by
  have := A_chainLaw_prob hf N
  exact (SMd_memLp hf N l k j).integrable one_le_two

theorem SM2d_int (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (k : ℤ) (j : ℕ) :
    Integrable ((Sk N k).indicator (M2d f N l j)) (chainLaw f N) := by
  have := A_chainLaw_prob hf N
  have h1 := (SMd_memLp hf N l k j).integrable_sq
  have h2 : Integrable ((Sk N k).indicator (Ad f N l j)) (chainLaw f N) := by
    refine Integrable.of_bound (C := j * (Real.sqrt (sigmaSq N l) ^ 2 * C2 N))
      ((Ad_meas hf N l j).indicator (Sk_meas N k)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have hb := Ad_bound hf N l j ω
    have h0 : 0 ≤ (j : ℝ) * (Real.sqrt (sigmaSq N l) ^ 2 * C2 N) := by linarith [hb.1]
    by_cases h : ω ∈ Sk N k
    · rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
    · rw [indicator_of_notMem h, norm_zero]; exact h0
  refine (h1.sub h2).congr (Eventually.of_forall fun ω => ?_)
  by_cases h : ω ∈ Sk N k
  · simp [indicator_of_mem h, M2d]
  · simp [indicator_of_notMem h]

theorem Ad_succ (N : ℕ) (l : ℝ) (j : ℕ) (ω : Omega N) :
    Ad f N l (j + 1) ω = Ad f N l j ω + stepVar f N l (chain f N l j ω) := by
  unfold Ad; rw [Finset.sum_range_succ]

theorem SMd_trunc (N : ℕ) (l : ℝ) (k : ℤ) (j : ℕ) (ω : Omega N) :
    (Sk N k).indicator (Md f N l j) (trunc j ω) = (Sk N k).indicator (Md f N l j) ω := by
  by_cases h : ω ∈ Sk N k
  · have h' : trunc j ω ∈ Sk N k := h
    rw [indicator_of_mem h, indicator_of_mem h', Md_trunc N l (le_refl j)]
  · have h' : trunc j ω ∉ Sk N k := h
    rw [indicator_of_notMem h, indicator_of_notMem h']

theorem disc_inc (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (k : ℤ) (j : ℕ) (A : Set (Omega N))
    (hA : MeasurableSet[G N j] A) :
    ∫ ω in A ∩ Sk N k, Md f N l (j + 1) ω ∂(chainLaw f N) =
      ∫ ω in A ∩ Sk N k, Md f N l j ω ∂(chainLaw f N) ∧
    ∫ ω in A ∩ Sk N k, M2d f N l (j + 1) ω ∂(chainLaw f N) =
      ∫ ω in A ∩ Sk N k, M2d f N l j ω ∂(chainLaw f N) := by
  have := A_chainLaw_prob hf N
  obtain ⟨A', hA', rfl⟩ := (MeasurableSpace.measurableSet_comap).1 hA
  have hAS : MeasurableSet (A' ∩ Sk N k) := hA'.inter (Sk_meas N k)
  have hT : trunc j ⁻¹' A' ∩ Sk N k = trunc j ⁻¹' (A' ∩ Sk N k) := Set.ext fun ω => Iff.rfl
  have hTm : MeasurableSet (trunc j ⁻¹' (A' ∩ Sk N k)) := (trunc_meas j) hAS
  have hTS : trunc j ⁻¹' (A' ∩ Sk N k) ⊆ Sk N k := fun ω h => h.2
  rw [hT]
  have hon : ∀ g : Omega N → ℝ, Integrable ((Sk N k).indicator g) (chainLaw f N) →
      IntegrableOn g (trunc j ⁻¹' (A' ∩ Sk N k)) (chainLaw f N) := fun g hg =>
    ((integrable_indicator_iff (Sk_meas N k)).1 hg).mono_set hTS
  have hsub : ∀ g₁ g₂ : Omega N → ℝ, Integrable ((Sk N k).indicator g₁) (chainLaw f N) →
      Integrable ((Sk N k).indicator g₂) (chainLaw f N) →
      ∫ ω, (A' ∩ Sk N k).indicator 1 (trunc j ω) * (g₁ ω - g₂ ω) ∂(chainLaw f N) = 0 →
      ∫ ω in trunc j ⁻¹' (A' ∩ Sk N k), g₁ ω ∂(chainLaw f N) =
        ∫ ω in trunc j ⁻¹' (A' ∩ Sk N k), g₂ ω ∂(chainLaw f N) := by
    intro g₁ g₂ h₁ h₂ h0
    rw [← sub_eq_zero, ← integral_sub (hon g₁ h₁) (hon g₂ h₂), ← integral_indicator hTm, ← h0]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases hω : trunc j ω ∈ A' ∩ Sk N k
    · have : ω ∈ trunc j ⁻¹' (A' ∩ Sk N k) := hω
      simp only [indicator_of_mem this, indicator_of_mem hω, Pi.one_apply, one_mul]
    · have : ω ∉ trunc j ⁻¹' (A' ∩ Sk N k) := hω
      simp only [indicator_of_notMem this, indicator_of_notMem hω, zero_mul]
  constructor
  · refine hsub _ _ (SMd_int hf N l k (j + 1)) (SMd_int hf N l k j) ?_
    have h0 := incr_zero hf N l j (A' ∩ Sk N k) hAS (fun _ => 1) measurable_const (fun _ => rfl)
      (memLp_const 1) (Phi1 f N l) (Phi1_meas hf N l) (Phi1_zero hf N l) _ (Phi1_bound hf N l)
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Md_succ, Phi1, mul_one]
  · refine hsub _ _ (SM2d_int hf N l k (j + 1)) (SM2d_int hf N l k j) ?_
    have hY : MemLp ((Sk N k).indicator (Md f N l j)) 2 (chainLaw f N) := SMd_memLp hf N l k j
    have hYm : Measurable ((Sk N k).indicator (Md f N l j)) :=
      (Md_meas hf N l j).indicator (Sk_meas N k)
    have h1 := incr_zero hf N l j (A' ∩ Sk N k) hAS _ hYm (SMd_trunc N l k j) hY
      (Phi1 f N l) (Phi1_meas hf N l) (Phi1_zero hf N l) _ (Phi1_bound hf N l)
    have h1i := incr_integrable hf N l j (A' ∩ Sk N k) hAS _ hYm hY
      (Phi1 f N l) (Phi1_meas hf N l) _ (Phi1_bound hf N l)
    have h2 := incr_zero hf N l j (A' ∩ Sk N k) hAS (fun _ => 1) measurable_const (fun _ => rfl)
      (memLp_const 1) (Phi2 f N l) (Phi2_meas hf N l) (Phi2_zero hf N l) _ (Phi2_bound hf N l)
    have h2i := incr_integrable hf N l j (A' ∩ Sk N k) hAS (fun _ => 1) measurable_const
      (memLp_const 1) (Phi2 f N l) (Phi2_meas hf N l) _ (Phi2_bound hf N l)
    have hsum : ∫ ω, (A' ∩ Sk N k).indicator 1 (trunc j ω) *
        (M2d f N l (j + 1) ω - M2d f N l j ω) ∂(chainLaw f N) =
        2 * ∫ ω, (A' ∩ Sk N k).indicator 1 (trunc j ω) * (Sk N k).indicator (Md f N l j) ω *
          Phi1 f N l (chain f N l j ω) (ω.2 j) ∂(chainLaw f N) +
        ∫ ω, (A' ∩ Sk N k).indicator 1 (trunc j ω) * (fun _ => (1 : ℝ)) ω *
          Phi2 f N l (chain f N l j ω) (ω.2 j) ∂(chainLaw f N) := by
      rw [← integral_const_mul, ← integral_add (h1i.const_mul 2) h2i]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases hω : trunc j ω ∈ A' ∩ Sk N k
      · have hS : ω ∈ Sk N k := hω.2
        simp only [indicator_of_mem hω, indicator_of_mem hS, Pi.one_apply, one_mul, mul_one]
        have hM := Md_succ (f := f) N l j ω
        simp only [M2d, Ad_succ, Phi1, Phi2]
        rw [show Md f N l (j + 1) ω = Md f N l j ω +
          (incr f N l (chain f N l j ω) (ω.2 j) - stepMean f N l (chain f N l j ω)) by linarith]
        ring
      · simp [indicator_of_notMem hω]
    rw [hsum, h1, h2]; ring

end Roberts1997.RWM.A


namespace Roberts1997.RWM.A

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

theorem eval0_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x 0) := by fun_prop

theorem Xc_meas (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (t : ℝ≥0) : Measurable (Xc f N l t) :=
  toE1_meas.comp (Ud_meas hf N l _)

theorem Bc_meas (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (t : ℝ≥0) : Measurable (Bc f N l t) :=
  toE1_meas.comp (Bd_meas hf N l _)

theorem Ac_meas (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (t : ℝ≥0) (i j : Fin 1) :
    Measurable (fun w => Ac f N l t w i j) := Ad_meas hf N l _

theorem Xc_adapted (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (t : ℝ≥0) :
    Measurable[natFilt (Xc f N l) (Bc f N l) (Ac f N l) t] (Xc f N l t) := by
  rw [measurable_iff_comap_le]
  refine le_inf ?_ (Xc_meas hf N l t).comap_le
  exact le_iSup_of_le (⟨t, le_rfl⟩ : {s : ℝ≥0 // s ≤ t}) (le_sup_left.trans le_sup_left)

theorem Bc_adapted (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (t : ℝ≥0) :
    Measurable[natFilt (Xc f N l) (Bc f N l) (Ac f N l) t] (Bc f N l t) := by
  rw [measurable_iff_comap_le]
  refine le_inf ?_ (Bc_meas hf N l t).comap_le
  exact le_iSup_of_le (⟨t, le_rfl⟩ : {s : ℝ≥0 // s ≤ t}) (le_sup_right.trans le_sup_left)

theorem Ac_adapted (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (t : ℝ≥0) (i j : Fin 1) :
    Measurable[natFilt (Xc f N l) (Bc f N l) (Ac f N l) t] (fun w => Ac f N l t w i j) := by
  rw [measurable_iff_comap_le]
  refine le_inf ?_ (Ac_meas hf N l t i j).comap_le
  exact le_iSup_of_le (⟨t, le_rfl⟩ : {s : ℝ≥0 // s ≤ t})
    (le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le j le_rfl)))

theorem natFilt_le_G (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (s : ℝ≥0) :
    natFilt (Xc f N l) (Bc f N l) (Ac f N l) s ≤ G N (Nat.floor ((N : ℝ≥0) * s)) := by
  refine le_trans inf_le_left (iSup_le fun u => ?_)
  have hu : Nat.floor ((N : ℝ≥0) * u.val) ≤ Nat.floor ((N : ℝ≥0) * s) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left u.2 (by positivity))
  refine sup_le (sup_le ?_ ?_) (iSup_le fun i => iSup_le fun j => ?_)
  · exact (toE1_meas.comp (Ud_measG hf N l hu)).comap_le
  · exact (toE1_meas.comp (Bd_measG hf N l hu)).comap_le
  · exact (Ad_measG hf N l hu).comap_le

theorem M_eq (N : ℕ) (l : ℝ) (t : ℝ≥0) (w : Omega N) :
    Xc f N l t w 0 - Bc f N l t w 0 = Md f N l (Nat.floor ((N : ℝ≥0) * t)) w := rfl

theorem A_eq (N : ℕ) (l : ℝ) (t : ℝ≥0) (w : Omega N) :
    Ac f N l t w 0 0 = Ad f N l (Nat.floor ((N : ℝ≥0) * t)) w := rfl

theorem mart_core (hf : IsRegularTarget f) (N : ℕ) (hN : 0 < N) (l : ℝ) (k : ℤ)
    (Z : ℕ → Omega N → ℝ) (Mc : ℝ≥0 → Omega N → ℝ)
    (hMc : ∀ t, Mc t = Z (Nat.floor ((N : ℝ≥0) * t)))
    (hint : ∀ j, Integrable ((Sk N k).indicator (Z j)) (chainLaw f N))
    (had : ∀ t, StronglyMeasurable[natFilt (Xc f N l) (Bc f N l) (Ac f N l) t] (Mc t))
    (hinc : ∀ j A, MeasurableSet[G N j] A →
      ∫ ω in A ∩ Sk N k, Z (j + 1) ω ∂(chainLaw f N) = ∫ ω in A ∩ Sk N k, Z j ω ∂(chainLaw f N)) :
    EthierKurtz.IsSourceLocalMartingale (condLaw f N k)
      (natFilt (Xc f N l) (Bc f N l) (Ac f N l)) Mc := by
  have := condLaw_prob hf hN k
  have hm : Martingale Mc (natFilt (Xc f N l) (Bc f N l) (Ac f N l)) (condLaw f N k) := by
    refine mart_of_disc (condLaw f N k) _ (G N) N (fun i m h => G_mono N h)
      (natFilt_le_G hf N l) Z Mc hMc (fun j => integrable_cond hf N k _ (hint j)) had ?_
    intro j A hA
    rw [condLaw_setIntegral N k A (G_le N j _ hA), condLaw_setIntegral N k A (G_le N j _ hA),
      hinc j A hA]
  refine ⟨fun _ _ => ⊤, isLocalizingSequence_const_top _ _, fun n => ?_⟩
  simp only [stoppedProcess_const_top]
  exact hm

theorem mart_M' (hf : IsRegularTarget f) (N : ℕ) (hN : 0 < N) (l : ℝ) (k : ℤ) :
    EthierKurtz.IsSourceLocalMartingale (condLaw f N k)
      (natFilt (Xc f N l) (Bc f N l) (Ac f N l))
      (fun t w => Xc f N l t w 0 - Bc f N l t w 0) := by
  refine mart_core hf N hN l k (Md f N l) _ (fun t => funext fun w => M_eq N l t w)
    (SMd_int hf N l k) (fun t => ?_) (fun j A hA => (disc_inc hf N l k j A hA).1)
  exact ((eval0_cont.measurable.comp (Xc_adapted hf N l t)).sub
    (eval0_cont.measurable.comp (Bc_adapted hf N l t))).stronglyMeasurable

theorem mart_MM' (hf : IsRegularTarget f) (N : ℕ) (hN : 0 < N) (l : ℝ) (k : ℤ) :
    EthierKurtz.IsSourceLocalMartingale (condLaw f N k)
      (natFilt (Xc f N l) (Bc f N l) (Ac f N l))
      (fun t w => (Xc f N l t w 0 - Bc f N l t w 0) * (Xc f N l t w 0 - Bc f N l t w 0)
        - Ac f N l t w 0 0) := by
  refine mart_core hf N hN l k (M2d f N l) _
    (fun t => funext fun w => by rw [M_eq, A_eq, M2d, sq])
    (SM2d_int hf N l k) (fun t => ?_) (fun j A hA => (disc_inc hf N l k j A hA).2)
  have h1 := (eval0_cont.measurable.comp (Xc_adapted hf N l t)).sub
    (eval0_cont.measurable.comp (Bc_adapted hf N l t))
  exact ((h1.mul h1).sub (Ac_adapted hf N l t 0 0)).stronglyMeasurable

end Roberts1997.RWM.A


namespace Roberts1997.RWM.A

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

end Roberts1997.RWM.A



open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM

variable {f : ℝ → ℝ}

theorem cellMass_pos (hf : IsRegularTarget f) (k : ℤ) : 0 < cellMass f k := A.cellMass_pos' hf k

theorem cellMass_lt_top (hf : IsRegularTarget f) (k : ℤ) : cellMass f k < ∞ := A.cellMass_lt_top' hf k

theorem chain_measurable (f : ℝ → ℝ) (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (m : ℕ) :
    Measurable (chain f N l m) := A.A_chain_meas hf N l m

theorem chain_stationary (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (m : ℕ) :
    Measure.map (chain f N l m) (chainLaw f N) = target f N := A.chain_stat hf N l m

theorem condLaw_isProb (hf : IsRegularTarget f) (N : ℕ) (hN : 2 ≤ N) (k : ℤ) :
    IsProbabilityMeasure (condLaw f N k) := A.condLaw_prob hf (by omega) k

theorem Xc_measurable (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (t : ℝ≥0) :
    Measurable (Xc f N l t) := A.Xc_meas hf N l t

theorem Bc_measurable (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (t : ℝ≥0) :
    Measurable (Bc f N l t) := A.Bc_meas hf N l t

theorem Ac_measurable (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (t : ℝ≥0) (i j : Fin 1) :
    Measurable (fun w => Ac f N l t w i j) := A.Ac_meas hf N l t i j

theorem Xc_cadlag (f : ℝ → ℝ) (N : ℕ) (l : ℝ) : EthierKurtz.HasCadlagPaths (Xc f N l) :=
  A.cadlag_floor N (fun m ω => toE1 (first (chain f N l m ω)))

theorem Bc_cadlag (f : ℝ → ℝ) (N : ℕ) (l : ℝ) : EthierKurtz.HasCadlagPaths (Bc f N l) :=
  A.cadlag_floor N (fun m ω => toE1 (A.Bd f N l m ω))

theorem Ac_cadlag (f : ℝ → ℝ) (N : ℕ) (l : ℝ) (i j : Fin 1) :
    EthierKurtz.HasCadlagPaths (fun t w => Ac f N l t w i j) :=
  A.cadlag_floor N (fun m ω => A.Ad f N l m ω)

theorem Ac_inc (hf : IsRegularTarget f) (N : ℕ) (hN : 2 ≤ N) (l : ℝ) (hl : 0 < l)
    (w : Omega N) (s t : ℝ≥0) (hst : s < t) :
    (Ac f N l t w - Ac f N l s w).PosSemidef := A.Ac_inc' hf N l w s t hst.le

theorem Xc_zero_law (hf : IsRegularTarget f) (N : ℕ) (hN : 2 ≤ N) (l : ℝ) (k : ℤ) :
    Measure.map (Xc f N l 0) (condLaw f N k) = Measure.map toE1 (condInit f k) :=
  A.Xc_zero_law' hf N (by omega) l k

theorem mart_M (hf : IsRegularTarget f) (N : ℕ) (hN : 2 ≤ N) (l : ℝ) (hl : 0 < l) (k : ℤ) :
    EthierKurtz.IsSourceLocalMartingale (condLaw f N k)
      (natFilt (Xc f N l) (Bc f N l) (Ac f N l))
      (fun t w => Xc f N l t w 0 - Bc f N l t w 0) := A.mart_M' hf N (by omega) l k

theorem mart_MM (hf : IsRegularTarget f) (N : ℕ) (hN : 2 ≤ N) (l : ℝ) (hl : 0 < l) (k : ℤ) :
    EthierKurtz.IsSourceLocalMartingale (condLaw f N k)
      (natFilt (Xc f N l) (Bc f N l) (Ac f N l))
      (fun t w => (Xc f N l t w 0 - Bc f N l t w 0) * (Xc f N l t w 0 - Bc f N l t w 0)
        - Ac f N l t w 0 0) := A.mart_MM' hf N (by omega) l k

end Roberts1997.RWM


