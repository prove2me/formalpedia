-- Prove2me | Definitions.hex_0f.hex_ad.Def_Roberts1997_RWM_LibB3b
-- name    : Roberts1997_RWM_LibB3b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:22:38.848911+00:00
-- url     : https://prove2.me/theorems/0fad15ca-1c65-5f23-bfc3-211f22d03dda
-- title:
--   Library: one-step analysis of the RWM move (part 2)
-- statement:
--   Part of the proved analytic core of Theorem 1.1 of Roberts–Gelman–Gilks (1997): the one-step analysis of the random walk Metropolis move from a state $x\in\mathbb R^n$. Writing the log acceptance ratio as $\Lambda=\Delta_1+W$, with $\Delta_1$ the first-coordinate contribution and $W=G+m+Q+\mathrm{Rem}$ where $G=\sigma_n\sum_{i\ge2}L'(x_i)\xi_i\sim N(0,l^2R_n)$, $m=-l^2S_n/2$, $Q$ a centred quadratic term and $\mathrm{Rem}$ the Taylor remainder, this unit proves explicit pointwise bounds on the one-step mean and variance of the first-coordinate increment in terms of $|R_n-I|$, $|S_n-I|$ and the remainder size. These bounds feed the $L^1(\pi_n)$ convergence of the drift and variance characteristics.
--
--   **Formalization Note** Helpers are in `Roberts1997.RWM.B3`.
-- source:
--   Roberts, Gelman, Gilks (1997), Ann. Appl. Probab. 7(1) 110-120, https://doi.org/10.1214/aoap/1034625254, Section 2 (proof of Theorem 1.1); Ethier-Kurtz (1986) Ch. 7 Thm 4.1

import Definitions.hex_71.hex_4c.Def_Roberts1997_RWM_LibB3a


namespace Roberts1997.RWM.B3

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

noncomputable def psi (μ v : ℝ) : ℝ := ∫ y, gmin y ∂(gaussianReal μ v.toNNReal)

lemma sigmaSq_succ (m : ℕ) (l : ℝ) : sigmaSq (m + 1) l = l ^ 2 / m := by
  unfold sigmaSq; rw [cast_sub_one]

lemma Gf_measurable {m : ℕ} (s : ℝ) (y : Fin m → ℝ) : Measurable (Gf f s y) := by
  unfold Gf; fun_prop

lemma D_bound1 {K1 : ℝ}
    (hK1 : ∀ y h : ℝ, |Real.log (f (y + h)) - Real.log (f y) - logD f y * h| ≤ K1 * h ^ 2)
    (x0 σ a : ℝ) :
    |(Real.log (f (x0 + σ * a)) - Real.log (f x0)) - (σ * logD f x0) * a| ≤ (K1 * σ ^ 2) * a ^ 2 := by
  have := hK1 x0 (σ * a)
  calc _ = |Real.log (f (x0 + σ * a)) - Real.log (f x0) - logD f x0 * (σ * a)| := by ring_nf
    _ ≤ K1 * (σ * a) ^ 2 := this
    _ = _ := by ring

lemma D_bound2 {K1 : ℝ}
    (hK1 : ∀ y h : ℝ, |Real.log (f (y + h)) - Real.log (f y) - logD f y * h| ≤ K1 * h ^ 2)
    (x0 σ a : ℝ) :
    |Real.log (f (x0 + σ * a)) - Real.log (f x0)| ≤ |σ * logD f x0| * |a| + (K1 * σ ^ 2) * a ^ 2 := by
  have := D_bound1 hK1 x0 σ a
  calc _ = |((Real.log (f (x0 + σ * a)) - Real.log (f x0)) - (σ * logD f x0) * a)
        + (σ * logD f x0) * a| := by ring_nf
    _ ≤ _ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (σ * logD f x0) a]; linarith

lemma D_measurable (hf : IsRegularTarget f) (x0 σ : ℝ) :
    Measurable (fun a : ℝ => Real.log (f (x0 + σ * a)) - Real.log (f x0)) := by
  have : Measurable (fun a : ℝ => x0 + σ * a) := by fun_prop
  exact ((Lf_continuous hf).measurable.comp this).sub measurable_const

lemma var_pt (hf : IsRegularTarget f) {K1 : ℝ} (hK10 : 0 ≤ K1)
    (hK1 : ∀ y h : ℝ, |Real.log (f (y + h)) - Real.log (f y) - logD f y * h| ≤ K1 * h ^ 2)
    (m : ℕ) (l : ℝ) (x : Fin (m + 1) → ℝ) (σ : ℝ) (hσ : σ = Real.sqrt (sigmaSq (m + 1) l))
    (hv : 0 < ∑ j : Fin m, (σ * logD f (x j.succ)) ^ 2) :
    |stepSq f (m + 1) l x - σ ^ 2 * psi (∑ j : Fin m, σ ^ 2 * logD2 f (x j.succ) / 2)
        (∑ j : Fin m, (σ * logD f (x j.succ)) ^ 2)|
      ≤ σ ^ 2 * (2 * |σ * logD f (x 0)| + 3 * (K1 * σ ^ 2) +
        ((∑ j : Fin m, ∫ z, |rem2 f (x j.succ) (σ * z)| ∂(gaussianReal 0 1)) +
          Real.sqrt (2 * ∑ j : Fin m, (σ ^ 2 * logD2 f (x j.succ) / 2) ^ 2))) := by
  set y : Fin m → ℝ := fun j => x j.succ with hy
  rw [stepSq_split hf, ← hσ]
  have hfac : ∫ p, σ ^ 2 * p.1 ^ 2 * gmin ((Real.log (f (x 0 + σ * p.1)) - Real.log (f (x 0)))
      + Wf f σ y p.2) ∂(Pm m) = σ ^ 2 * ∫ p, p.1 ^ 2 * gmin ((Real.log (f (x 0 + σ * p.1))
        - Real.log (f (x 0))) + Wf f σ y p.2) ∂(Pm m) := by
    rw [← integral_const_mul]; congr 1; ext p; ring
  rw [hfac]
  have h4 := E_iv (D_measurable hf (x 0) σ) (Wf_measurable hf σ y) (σ * logD f (x 0)) (K1 * σ ^ 2)
    (by positivity) (D_bound2 hK1 (x 0) σ)
  rw [E_iii] at h4
  have hWG := WG_bound hf σ y
  have hg := (gen_gauss_approx (gam m) (Wf_measurable hf σ y) (Gf_measurable σ y)
    (∑ j : Fin m, σ ^ 2 * logD2 f (y j) / 2) (∑ j : Fin m, (σ * logD f (y j)) ^ 2) hv
    (G_law m _ (fun j => σ * logD f (y j))) hWG.1 _ hWG.2).1
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg σ)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
  unfold psi
  calc _ ≤ |∫ p, p.1 ^ 2 * gmin ((Real.log (f (x 0 + σ * p.1)) - Real.log (f (x 0)))
        + Wf f σ y p.2) ∂(Pm m) - ∫ η, gmin (Wf f σ y η) ∂(gam m)| +
        |∫ η, gmin (Wf f σ y η) ∂(gam m) - ∫ z, gmin z ∂(gaussianReal
          (∑ j : Fin m, σ ^ 2 * logD2 f (y j) / 2) (∑ j : Fin m, (σ * logD f (y j)) ^ 2).toNNReal)| :=
        abs_sub_le _ _ _
    _ ≤ _ := by linarith

lemma drift_pt (hf : IsRegularTarget f) {K1 : ℝ} (hK10 : 0 ≤ K1)
    (hK1 : ∀ y h : ℝ, |Real.log (f (y + h)) - Real.log (f y) - logD f y * h| ≤ K1 * h ^ 2)
    (m : ℕ) (l : ℝ) (x : Fin (m + 1) → ℝ) (σ : ℝ) (hσ : σ = Real.sqrt (sigmaSq (m + 1) l))
    (hv : 0 < ∑ j : Fin m, (σ * logD f (x j.succ)) ^ 2) (δ : ℝ) (hδ : 0 < δ) :
    |stepMean f (m + 1) l x - σ * (σ * logD f (x 0)) *
        (psi (∑ j : Fin m, σ ^ 2 * logD2 f (x j.succ) / 2) (∑ j : Fin m, (σ * logD f (x j.succ)) ^ 2) -
          Phi ((∑ j : Fin m, σ ^ 2 * logD2 f (x j.succ) / 2) /
            Real.sqrt (∑ j : Fin m, (σ * logD f (x j.succ)) ^ 2)))|
      ≤ σ * (2 * (K1 * σ ^ 2) + |σ * logD f (x 0)| *
        ((|σ * logD f (x 0)| + ((∑ j : Fin m, ∫ z, |rem2 f (x j.succ) (σ * z)| ∂(gaussianReal 0 1)) +
          Real.sqrt (2 * ∑ j : Fin m, (σ ^ 2 * logD2 f (x j.succ) / 2) ^ 2))) +
         2 * δ / Real.sqrt (∑ j : Fin m, (σ * logD f (x j.succ)) ^ 2) +
         (|σ * logD f (x 0)| + ((∑ j : Fin m, ∫ z, |rem2 f (x j.succ) (σ * z)| ∂(gaussianReal 0 1)) +
          Real.sqrt (2 * ∑ j : Fin m, (σ ^ 2 * logD2 f (x j.succ) / 2) ^ 2))) / δ)) := by
  set y : Fin m → ℝ := fun j => x j.succ with hy
  set s := σ * logD f (x 0) with hs
  set mu := ∑ j : Fin m, σ ^ 2 * logD2 f (y j) / 2 with hmu
  set v := ∑ j : Fin m, (σ * logD f (y j)) ^ 2 with hvdef
  set e := (∑ j : Fin m, ∫ z, |rem2 f (y j) (σ * z)| ∂(gaussianReal 0 1)) +
          Real.sqrt (2 * ∑ j : Fin m, (σ ^ 2 * logD2 f (y j) / 2) ^ 2) with he
  rw [stepMean_split hf, ← hσ]
  have hfac : ∫ p, σ * p.1 * gmin ((Real.log (f (x 0 + σ * p.1)) - Real.log (f (x 0)))
      + Wf f σ y p.2) ∂(Pm m) = σ * ∫ p, p.1 * gmin ((Real.log (f (x 0 + σ * p.1))
        - Real.log (f (x 0))) + Wf f σ y p.2) ∂(Pm m) := by
    rw [← integral_const_mul]; congr 1; ext p; ring
  rw [hfac]
  have h1 := E_i (D_measurable hf (x 0) σ) (Wf_measurable hf σ y) s (K1 * σ ^ 2)
    (by positivity) (D_bound1 hK1 (x 0) σ)
  rw [E_ii (Wf_measurable hf σ y) s] at h1
  have hYm : Measurable (fun p : ℝ × (Fin m → ℝ) => s * p.1 + Wf f σ y p.2) :=
    (measurable_const.mul measurable_fst).add ((Wf_measurable hf σ y).comp measurable_snd)
  rw [integral_gder_eq _ hYm] at h1
  have hWG := WG_bound hf σ y
  have hGm : Measurable (fun p : ℝ × (Fin m → ℝ) => Gf f σ y p.2) :=
    (Gf_measurable σ y).comp measurable_snd
  have hlaw : (Pm m).map (fun p : ℝ × (Fin m → ℝ) => Gf f σ y p.2) =
      gaussianReal mu v.toNNReal := by
    have : (fun p : ℝ × (Fin m → ℝ) => Gf f σ y p.2) = Gf f σ y ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (Gf_measurable σ y) measurable_snd, Measure.map_snd_prod]
    simp only [measure_univ, one_smul]
    exact G_law m _ (fun j => σ * logD f (y j))
  have hfst : Integrable (fun p : ℝ × (Fin m → ℝ) => p.1) (Pm m) := by
    have := integrable_fst_abs_pow m 1
    simp only [pow_one] at this
    exact this.mono' measurable_fst.aestronglyMeasurable (ae_of_all _ fun p => by simp)
  have hint : Integrable (fun p : ℝ × (Fin m → ℝ) => (s * p.1 + Wf f σ y p.2) - Gf f σ y p.2)
      (Pm m) := by
    have := (hfst.const_mul s).add (hWG.1.comp_snd (gaussianReal 0 1))
    refine this.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply]; ring
  have hbd : ∫ p, |(s * p.1 + Wf f σ y p.2) - Gf f σ y p.2| ∂(Pm m) ≤ |s| + e := by
    have i2 : Integrable (fun p : ℝ × (Fin m → ℝ) => |s| * |p.1| + |Wf f σ y p.2 - Gf f σ y p.2|)
        (Pm m) := (hfst.abs.const_mul _).add (hWG.1.abs.comp_snd (gaussianReal 0 1))
    calc _ ≤ ∫ p, (|s| * |p.1| + |Wf f σ y p.2 - Gf f σ y p.2|) ∂(Pm m) := by
          refine integral_mono hint.abs i2 (fun p => ?_)
          simp only
          rw [show s * p.1 + Wf f σ y p.2 - Gf f σ y p.2 =
            s * p.1 + (Wf f σ y p.2 - Gf f σ y p.2) by ring, ← abs_mul]
          exact abs_add_le _ _
      _ = |s| * ∫ a, |a| ∂(gaussianReal 0 1) + ∫ η, |Wf f σ y η - Gf f σ y η| ∂(gam m) := by
          have h2 := integral_fun_snd (μ := gaussianReal 0 1) (ν := gam m)
            (fun η => |Wf f σ y η - Gf f σ y η|)
          simp only [probReal_univ, one_smul] at h2
          rw [integral_add (hfst.abs.const_mul _) (hWG.1.abs.comp_snd (gaussianReal 0 1)),
            integral_const_mul, int_fst (fun a => |a|)]
          exact congrArg _ h2
      _ ≤ |s| * 1 + e := by
          gcongr
          · exact gauss_abs_moments.1
          · exact hWG.2
      _ = |s| + e := by ring
  have hg := gen_gauss_approx (Pm m) hYm hGm mu v hv hlaw hint _ hbd
  have hg1 := hg.1
  have hg2 := hg.2 δ hδ
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  rw [mul_assoc σ s, ← mul_sub, abs_mul, abs_of_nonneg hσ0]
  refine mul_le_mul_of_nonneg_left ?_ hσ0
  unfold psi
  set I1 := ∫ p, p.1 * gmin ((Real.log (f (x 0 + σ * p.1)) - Real.log (f (x 0)))
        + Wf f σ y p.2) ∂(Pm m)
  set Ig := ∫ p, gmin (s * p.1 + Wf f σ y p.2) ∂(Pm m)
  set Pr := (Pm m).real {p | 0 ≤ s * p.1 + Wf f σ y p.2}
  set ps := ∫ z, gmin z ∂(gaussianReal mu v.toNNReal)
  have : I1 - s * (ps - Phi (mu / Real.sqrt v)) =
      (I1 - s * (Ig - Pr)) + s * ((Ig - ps) - (Pr - Phi (mu / Real.sqrt v))) := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul s]
  have : |(Ig - ps) - (Pr - Phi (mu / Real.sqrt v))| ≤ (|s| + e) + (2 * δ / Real.sqrt v + (|s| + e) / δ) :=
    (abs_sub _ _).trans (add_le_add hg1 hg2)
  have h3 : |s| * |(Ig - ps) - (Pr - Phi (mu / Real.sqrt v))| ≤
      |s| * ((|s| + e) + (2 * δ / Real.sqrt v + (|s| + e) / δ)) :=
    mul_le_mul_of_nonneg_left this (abs_nonneg _)
  nlinarith [h1, h3]

end Roberts1997.RWM.B3


namespace Roberts1997.RWM.B3

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

instance innovLaw_isProb_B3 (N : ℕ) : IsProbabilityMeasure (innovLaw N) := by
  unfold innovLaw; infer_instance

lemma stepMean_meas (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) : Measurable (stepMean f N l) :=
  ((stepDiff_measurable hf N l).stronglyMeasurable.integral_prod_right'
    (ν := innovLaw N)).measurable

lemma stepSq_meas (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) : Measurable (stepSq f N l) :=
  (((stepDiff_measurable hf N l).pow_const 2).stronglyMeasurable.integral_prod_right'
    (ν := innovLaw N)).measurable

lemma stepVar_meas (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) : Measurable (stepVar f N l) :=
  (stepSq_meas hf N l).sub ((stepMean_meas hf N l).pow_const 2)

lemma sigmaSq_nonneg {N : ℕ} (hN : 2 ≤ N) (l : ℝ) : 0 ≤ sigmaSq N l := by
  unfold sigmaSq
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact div_nonneg (sq_nonneg l) (by linarith)

lemma stepVar_bounds' (hf : IsRegularTarget f) (l : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (x : Fin N → ℝ) : 0 ≤ stepVar f N l x ∧ stepVar f N l x ≤ sigmaSq N l := by
  set σ := Real.sqrt (sigmaSq N l)
  have hσ2 : σ ^ 2 = sigmaSq N l := Real.sq_sqrt (sigmaSq_nonneg hN l)
  have hN0 : 0 < N := by omega
  set D : (Fin N → ℝ) × unitInterval → ℝ := fun e => first (step f N l x e) - first x
  have hDm : Measurable D := (stepDiff_measurable hf N l).comp (measurable_const.prodMk measurable_id)
  have hDb : ∀ e, |D e| ≤ σ * |first e.1| := by
    intro e; simp only [D]; rw [first_step_sub]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    · simp only [abs_zero]; positivity
  have iD : Integrable D (innovLaw N) := by
    refine ((((integrable_abs_first_pow N 1).comp_fst (volume : Measure unitInterval)).const_mul σ)).mono'
      hDm.aestronglyMeasurable (ae_of_all _ fun e => ?_)
    simpa using hDb e
  have iD2 : Integrable (fun e => D e ^ 2) (innovLaw N) := by
    refine ((((integrable_abs_first_pow N 2).comp_fst (volume : Measure unitInterval)).const_mul (σ ^ 2))).mono'
      (hDm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun e => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    calc |D e| ^ 2 ≤ (σ * |first e.1|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hDb e) 2
      _ = σ ^ 2 * |first e.1| ^ 2 := by ring
  have hM : stepMean f N l x = ∫ e, D e ∂(innovLaw N) := rfl
  have hS : stepSq f N l x = ∫ e, D e ^ 2 ∂(innovLaw N) := rfl
  constructor
  · unfold stepVar
    rw [hM, hS]
    set c := ∫ e, D e ∂(innovLaw N)
    have h0 : 0 ≤ ∫ e, (D e - c) ^ 2 ∂(innovLaw N) := integral_nonneg (fun e => sq_nonneg _)
    have hexp : ∫ e, (D e - c) ^ 2 ∂(innovLaw N) = ∫ e, D e ^ 2 ∂(innovLaw N) - c ^ 2 := by
      have : (fun e => (D e - c) ^ 2) = fun e => (D e ^ 2 - (2 * c) * D e) + c ^ 2 := by
        ext e; ring
      rw [this]
      have i3 : Integrable (fun e => D e ^ 2 - (2 * c) * D e) (innovLaw N) :=
        iD2.sub (iD.const_mul _)
      rw [integral_add i3 (integrable_const _), integral_sub iD2 (iD.const_mul _),
        integral_const_mul]
      simp; ring
    linarith
  · unfold stepVar
    have hSq : stepSq f N l x ≤ σ ^ 2 := by
      rw [stepSq_eq hf]
      calc ∫ ξ, σ ^ 2 * first ξ ^ 2 * accept f N x (x + σ • ξ) ∂(gam N)
          ≤ ∫ ξ, σ ^ 2 * first ξ ^ 2 ∂(gam N) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun ξ => ?_)
              ((integrable_first_sq N).const_mul _) (ae_of_all _ fun ξ => ?_)
            · have := (accept_mem hf x (x + σ • ξ)).1; positivity
            · have := (accept_mem hf x (x + σ • ξ)).2
              have h0 : 0 ≤ σ ^ 2 * first ξ ^ 2 := by positivity
              simpa using mul_le_of_le_one_right h0 this
        _ = σ ^ 2 := by rw [integral_const_mul, integral_first_sq hN0, mul_one]
    nlinarith [sq_nonneg (stepMean f N l x)]

lemma stepMean_bound' (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (r : ℝ) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → ℝ, |first x| ≤ r →
      |stepMean f N l x| ≤ C / N := by
  obtain ⟨K1, hK10, hK1⟩ := taylor1 hf
  obtain ⟨K, hK0, hKl, _⟩ := logD_lip hf
  set Cr := |logD f 0| + K * |r|
  refine ⟨2 * l ^ 2 * (2 * K1 * l + Cr), ?_⟩
  intro N hN x hx
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  set σ := Real.sqrt (sigmaSq (m + 1) l) with hσ
  have hσ2 : σ ^ 2 = l ^ 2 / m := by rw [hσ, Real.sq_sqrt (sigmaSq_nonneg hN l), sigmaSq_succ]
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσl : σ ≤ l := by
    rw [← abs_of_pos hl, ← abs_of_nonneg hσ0]; apply sq_le_sq.1
    rw [hσ2]; exact div_le_self (sq_nonneg l) hm
  have hc : |logD f (x 0)| ≤ Cr := by
    have := hKl (x 0) 0
    have hx0 : |x 0| ≤ |r| := by rw [first_eq_zero] at hx; exact hx.trans (le_abs_self r)
    have h1 : |logD f (x 0)| ≤ |logD f 0| + |logD f (x 0) - logD f 0| := by
      have := abs_add_le (logD f 0) (logD f (x 0) - logD f 0); simpa using this
    have h2 : K * |x 0 - 0| ≤ K * |r| := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hx0 hK0
    linarith
  set y : Fin m → ℝ := fun j => x j.succ
  set s := σ * logD f (x 0)
  rw [stepMean_split hf, ← hσ]
  have hfac : ∫ p, σ * p.1 * gmin ((Real.log (f (x 0 + σ * p.1)) - Real.log (f (x 0)))
      + Wf f σ y p.2) ∂(Pm m) = σ * ∫ p, p.1 * gmin ((Real.log (f (x 0 + σ * p.1))
        - Real.log (f (x 0))) + Wf f σ y p.2) ∂(Pm m) := by
    rw [← integral_const_mul]; congr 1; ext p; ring
  rw [hfac]
  have h1 := E_i (D_measurable hf (x 0) σ) (Wf_measurable hf σ y) s (K1 * σ ^ 2)
    (by positivity) (D_bound1 hK1 (x 0) σ)
  rw [E_ii (Wf_measurable hf σ y) s] at h1
  have hYm : Measurable (fun p : ℝ × (Fin m → ℝ) => s * p.1 + Wf f σ y p.2) :=
    (measurable_const.mul measurable_fst).add ((Wf_measurable hf σ y).comp measurable_snd)
  have hg : |∫ p, gder (s * p.1 + Wf f σ y p.2) ∂(Pm m)| ≤ 1 := by
    refine abs_integral_le_integral_abs.trans ?_
    calc _ ≤ ∫ _p, (1 : ℝ) ∂(Pm m) :=
          integral_mono (integrable_gder_comp _ hYm).abs (integrable_const _)
            (fun p => abs_gder_le _)
      _ = 1 := by simp
  have hs : |s| ≤ σ * Cr := by
    simp only [s]; rw [abs_mul, abs_of_nonneg hσ0]; exact mul_le_mul_of_nonneg_left hc hσ0
  have hI : |∫ p, p.1 * gmin ((Real.log (f (x 0 + σ * p.1)) - Real.log (f (x 0)))
      + Wf f σ y p.2) ∂(Pm m)| ≤ 2 * (K1 * σ ^ 2) + σ * Cr := by
    have := abs_sub_abs_le_abs_sub (∫ p, p.1 * gmin ((Real.log (f (x 0 + σ * p.1))
      - Real.log (f (x 0))) + Wf f σ y p.2) ∂(Pm m)) (s * ∫ p, gder (s * p.1 + Wf f σ y p.2) ∂(Pm m))
    rw [abs_mul] at this
    nlinarith [abs_nonneg s]
  rw [abs_mul, abs_of_nonneg hσ0]
  have hN' : ((m + 1 : ℕ) : ℝ) ≤ 2 * m := by push_cast; linarith
  have hCr0 : 0 ≤ Cr := by positivity
  calc σ * |_| ≤ σ * (2 * (K1 * σ ^ 2) + σ * Cr) := mul_le_mul_of_nonneg_left hI hσ0
    _ = σ ^ 2 * (2 * K1 * σ + Cr) := by ring
    _ ≤ (l ^ 2 / m) * (2 * K1 * l + Cr) := by
        rw [hσ2]; gcongr
    _ ≤ 2 * l ^ 2 * (2 * K1 * l + Cr) / ((m + 1 : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by positivity)]
        have : 0 ≤ l ^ 2 * (2 * K1 * l + Cr) := by positivity
        nlinarith

end Roberts1997.RWM.B3


namespace Roberts1997.RWM.B3

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

lemma fLaw_isProb_B3 (hf : IsRegularTarget f) :
    IsProbabilityMeasure (volume.withDensity (fun y => ENNReal.ofReal (f y))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable f := by
    by_contra h
    have := integral_undef h
    rw [hf.integral_eq_one] at this; norm_num at this
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => (hf.pos y).le),
    hf.integral_eq_one, ENNReal.ofReal_one]

lemma target_isProb_B3 (hf : IsRegularTarget f) (N : ℕ) : IsProbabilityMeasure (target f N) := by
  haveI := fLaw_isProb_B3 hf
  unfold target; infer_instance

lemma L1_tendsto (hf : IsRegularTarget f) (l : ℝ) (F : ∀ N : ℕ, (Fin N → ℝ) → ℝ)
    (hFm : ∀ N, Measurable (F N)) (r : ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ N, 2 ≤ N → ∀ x : Fin N → ℝ, |first x| < r → |F N x| ≤ B)
    (hpt : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N0 : ℕ, ∀ N ≥ N0, ∀ x : Fin N → ℝ,
      |first x| < r → |Rn f N x - fisherI f| ≤ η → |Sn f N x - fisherI f| ≤ η →
        remE f N l x ≤ η → |F N x| ≤ ε) :
    Tendsto (fun N => ∫ x in {x : Fin N → ℝ | |first x| < r}, |F N x| ∂(target f N))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro a ha
  obtain ⟨η, hη, N0, hN0⟩ := hpt (a / 2) (by positivity)
  have hbad := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (good_prob hf l η hη)
  rw [ENNReal.toReal_zero] at hbad
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 hbad) (a / (2 * (B + 1))) (by positivity)
  refine ⟨max (max N0 N2) 2, fun N hN => ?_⟩
  haveI := target_isProb_B3 hf N
  have hN0' : N0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2'' : 2 ≤ N := le_trans (le_max_right _ _) hN
  set S : Set (Fin N → ℝ) := {x | |first x| < r}
  have hS : MeasurableSet S :=
    measurableSet_lt (first_measurable N).abs measurable_const
  set bad : Set (Fin N → ℝ) := {x | η < |Rn f N x - fisherI f| ∨
      η < |Sn f N x - fisherI f| ∨ η < remE f N l x}
  set bad' := toMeasurable (target f N) bad
  have hbad' : MeasurableSet bad' := measurableSet_toMeasurable _ _
  have hpbad : (target f N).real bad' < a / (2 * (B + 1)) := by
    have := hN2 N hN2'
    simp only [Function.comp_apply, Real.dist_eq, sub_zero] at this
    rw [abs_of_nonneg ENNReal.toReal_nonneg] at this
    rw [Measure.real, measure_toMeasurable]; exact this
  have hint1 : IntegrableOn (fun x => |F N x|) S (target f N) := by
    refine (integrable_const B).mono' (hFm N).abs.aestronglyMeasurable ?_
    exact (ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => by
      simpa using hB N hN2'' x hx)
  have hint2 : Integrable (fun x => a / 2 + B * bad'.indicator (fun _ => (1 : ℝ)) x)
      (target f N) :=
    (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hbad').const_mul B)
  have hle : ∫ x in S, |F N x| ∂(target f N) ≤
      ∫ x, (a / 2 + B * bad'.indicator (fun _ => (1 : ℝ)) x) ∂(target f N) := by
    refine (setIntegral_mono_on hint1 hint2.integrableOn hS (fun x hx => ?_)).trans
      (setIntegral_le_integral hint2 (ae_of_all _ fun x => ?_))
    · by_cases hxb : x ∈ bad'
      · simp only [Set.indicator_of_mem hxb, mul_one]
        have := hB N hN2'' x hx; linarith
      · simp only [Set.indicator_of_notMem hxb, mul_zero, add_zero]
        have hxb' : x ∉ bad := fun h => hxb (subset_toMeasurable _ _ h)
        simp only [bad, Set.mem_ofPred_eq, not_or, not_lt] at hxb'
        exact hN0 N hN0' x hx hxb'.1 hxb'.2.1 hxb'.2.2
    · simp only [Pi.zero_apply]
      have : 0 ≤ bad'.indicator (fun _ => (1 : ℝ)) x :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) x
      positivity
  rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hbad').const_mul B),
    integral_const_mul, integral_indicator_const _ hbad'] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg hS (fun x _ => abs_nonneg _))]
  have : B * (target f N).real bad' ≤ B * (a / (2 * (B + 1))) :=
    mul_le_mul_of_nonneg_left hpbad.le hB0
  have h3 : B * (a / (2 * (B + 1))) < a / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

lemma psi_mem (μ v : ℝ) : 0 ≤ psi μ v ∧ psi μ v ≤ 1 := by
  unfold psi
  constructor
  · exact integral_nonneg (fun y => (gmin_mem y).1)
  · calc _ ≤ ∫ _y, (1 : ℝ) ∂(gaussianReal μ v.toNNReal) :=
          integral_mono (integrable_gmin_comp _ measurable_id) (integrable_const _)
            (fun y => (gmin_mem y).2)
      _ = 1 := by simp

lemma Phi_mem (t : ℝ) : 0 ≤ Phi t ∧ Phi t ≤ 1 := by
  unfold Phi
  exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

lemma cont_RS (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ R S : ℝ, |R - fisherI f| ≤ η → |S - fisherI f| ≤ η →
      |psi (-(l ^ 2 * S) / 2) (l ^ 2 * R) - 2 * Phi (-(l * Real.sqrt (fisherI f)) / 2)| ≤ ε ∧
      |Phi ((-(l ^ 2 * S) / 2) / Real.sqrt (l ^ 2 * R)) - Phi (-(l * Real.sqrt (fisherI f)) / 2)|
        ≤ ε := by
  intro ε hε
  set I := fisherI f
  have hI := fisherI_pos hf
  have hv : 0 < l ^ 2 * I := by positivity
  have hsq : Real.sqrt (l ^ 2 * I) = l * Real.sqrt I := by
    rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]
  have hsI : 0 < Real.sqrt I := Real.sqrt_pos.2 hI
  set g1 : ℝ × ℝ → ℝ × ℝ := fun q => (-(l ^ 2 * q.2) / 2, l ^ 2 * q.1)
  have hg1 : Continuous g1 := by fun_prop
  set h1 : ℝ × ℝ → ℝ := fun q => psi (g1 q).1 (g1 q).2
  have hc1 : ContinuousAt h1 (I, I) :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ => ∫ y, gmin y ∂(gaussianReal p.1 p.2.toNNReal))
      (f := g1) (gauss_gmin_continuousAt (-(l ^ 2 * I) / 2) (l ^ 2 * I) hv) hg1.continuousAt
  have hv1 : h1 (I, I) = 2 * Phi (-(l * Real.sqrt I) / 2) := by
    simp only [h1, g1, psi]
    rw [gauss_gmin_value _ hv, hsq]
  set h2 : ℝ × ℝ → ℝ := fun q => Phi ((g1 q).1 / Real.sqrt ((g1 q).2))
  have hc2 : ContinuousAt h2 (I, I) := by
    refine Phi_continuous.continuousAt.comp ?_
    refine ContinuousAt.div (by fun_prop) ?_ ?_
    · exact (Real.continuous_sqrt.comp (by fun_prop : Continuous (fun q : ℝ × ℝ => l ^ 2 * q.1))).continuousAt
    · simp only [g1]; rw [hsq]; positivity
  have hv2 : h2 (I, I) = Phi (-(l * Real.sqrt I) / 2) := by
    simp only [h2, g1]; rw [hsq]
    congr 1
    have : l ^ 2 * I = (l * Real.sqrt I) ^ 2 := by rw [mul_pow, Real.sq_sqrt hI.le]
    rw [this]; field_simp
  obtain ⟨d1, hd1, H1⟩ := Metric.continuousAt_iff.1 hc1 ε hε
  obtain ⟨d2, hd2, H2⟩ := Metric.continuousAt_iff.1 hc2 ε hε
  refine ⟨min d1 d2 / 2, by positivity, fun R S hR hS => ?_⟩
  have hdist : dist (R, S) (I, I) < min d1 d2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have := lt_min hd1 hd2
    exact max_lt (by linarith) (by linarith)
  have e1 := H1 (lt_of_lt_of_le hdist (min_le_left _ _))
  have e2 := H2 (lt_of_lt_of_le hdist (min_le_right _ _))
  rw [Real.dist_eq, hv1] at e1
  rw [Real.dist_eq, hv2] at e2
  exact ⟨e1.le, e2.le⟩

lemma inv_sqrt_small (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m → 1 / Real.sqrt m ≤ ρ ∧ 1 / (m : ℝ) ≤ 1 / Real.sqrt m := by
  refine ⟨⌈1 / ρ ^ 2⌉₊ + 1, by omega, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm2 : 1 / ρ ^ 2 ≤ m := by
    have := Nat.le_ceil (1 / ρ ^ 2)
    have h2 : ((⌈1 / ρ ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at h2; linarith
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 (by linarith)
  constructor
  · rw [div_le_iff₀ hsm]
    have : 1 / ρ ≤ Real.sqrt m := by
      rw [show 1 / ρ = Real.sqrt ((1 / ρ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by rw [div_pow, one_pow]; exact hm2)
    rw [div_le_iff₀ hρ] at this; linarith
  · rw [div_le_div_iff₀ (by linarith) hsm, one_mul, one_mul]
    calc Real.sqrt m ≤ Real.sqrt m * Real.sqrt m := by
          have : 1 ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm1
          nlinarith
      _ = m := Real.mul_self_sqrt (by linarith)

lemma good_facts {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1) → ℝ) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ y, |logD2 f y| ≤ K) (σ : ℝ) (hσ : σ = Real.sqrt (sigmaSq (m + 1) l)) :
    σ = l / Real.sqrt m ∧ σ ^ 2 = l ^ 2 / m ∧
    ∑ j : Fin m, (σ * logD f (x j.succ)) ^ 2 = l ^ 2 * Rn f (m + 1) x ∧
    ∑ j : Fin m, σ ^ 2 * logD2 f (x j.succ) / 2 = -(l ^ 2 * Sn f (m + 1) x) / 2 ∧
    (∑ j : Fin m, ∫ z, |rem2 f (x j.succ) (σ * z)| ∂(gaussianReal 0 1)) = remE f (m + 1) l x ∧
    Real.sqrt (2 * ∑ j : Fin m, (σ ^ 2 * logD2 f (x j.succ) / 2) ^ 2) ≤ l ^ 2 * K / Real.sqrt m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hσ2 : σ ^ 2 = l ^ 2 / m := by
    rw [hσ, Real.sq_sqrt (sigmaSq_nonneg (by omega) l), sigmaSq_succ]
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  refine ⟨?_, hσ2, ?_, ?_, ?_, ?_⟩
  · rw [hσ, sigmaSq_succ, Real.sqrt_div (sq_nonneg l), Real.sqrt_sq hl.le]
  · rw [Rn_split]
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, hσ2]; field_simp
  · rw [Sn_split]
    have : ∑ j : Fin m, σ ^ 2 * logD2 f (x j.succ) / 2 =
        σ ^ 2 / 2 * ∑ j : Fin m, logD2 f (x j.succ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [this, hσ2]; field_simp
  · rw [remE_split]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold rem2 sig; rw [hσ]
  · have hsum : 2 * ∑ j : Fin m, (σ ^ 2 * logD2 f (x j.succ) / 2) ^ 2 ≤
        (l ^ 2 * K / Real.sqrt m) ^ 2 := by
      have hterm : ∀ j : Fin m, (σ ^ 2 * logD2 f (x j.succ) / 2) ^ 2 ≤ (σ ^ 2 * K / 2) ^ 2 := by
        intro j
        have hd : logD2 f (x j.succ) ^ 2 ≤ K ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK _) 2
        rw [show (σ ^ 2 * logD2 f (x j.succ) / 2) ^ 2 = (σ ^ 2 / 2) ^ 2 * logD2 f (x j.succ) ^ 2 by ring,
          show (σ ^ 2 * K / 2) ^ 2 = (σ ^ 2 / 2) ^ 2 * K ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
      have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      rw [div_pow, Real.sq_sqrt hm0.le]
      calc 2 * ∑ j : Fin m, (σ ^ 2 * logD2 f (x j.succ) / 2) ^ 2 ≤ 2 * (m * (σ ^ 2 * K / 2) ^ 2) := by
            linarith
        _ = (l ^ 2 * K) ^ 2 / m / 2 := by rw [hσ2]; field_simp
        _ ≤ (l ^ 2 * K) ^ 2 / m := by
            have : 0 ≤ (l ^ 2 * K) ^ 2 / m := by positivity
            linarith
    calc _ ≤ Real.sqrt ((l ^ 2 * K / Real.sqrt m) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = l ^ 2 * K / Real.sqrt m := Real.sqrt_sq (by positivity)

end Roberts1997.RWM.B3


