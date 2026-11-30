-- Prove2me | Definitions.hex_53.hex_ec.Def_Avram2004_EXL_U05Y
-- name    : Avram2004_EXL_U05Y
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:13:05.823893+00:00
-- url     : https://prove2.me/theorems/53ec5f51-0f2f-52d5-9210-dc44199f5323
-- title:
--   Spectrally negative Lévy library, unit 05Y
-- statement:
--   Unit 05Y of the supporting library for the exit-problem results of Avram, Kyprianou and Pistorius (2004) on spectrally negative Lévy processes $X$. Together the units establish: the strong Markov property of $X$ at stopping times; the Wiener–Hopf factorisation, i.e. the joint law of the running supremum $S_{e_q}$ and the reflected value $S_{e_q}-X_{e_q}$ at an independent exponential time $e_q$; the Laplace exponent $\psi$ and its right inverse $\Phi(q)$; the existence and uniqueness of the $q$-scale function $W^{(q)}$ characterised by $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx = 1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$; and first-passage and reflected-exit times as stopping times.
--
--   This unit contains only definitions and auxiliary lemmas used by later results; it states no theorem of the paper by itself.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Ann. Appl. Probab. 14(1), 215-238; https://arxiv.org/abs/math/0402034

import Definitions.hex_8c.hex_f0.Def_Avram2004_EXL_U05X
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Filter Topology

namespace Avram2004.Markov92562e40

open Filter Topology

theorem super_of_resolvent {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (Q : Measure Ω) [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 Q X)
    (β lam y : ℝ) (hlam : 0 ≤ lam) (hy : 0 ≤ y) (h : ℝ → ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hfl : ∀ z, 0 ≤ z → ENNReal.ofReal (lam * Real.exp z) ≤ f z)
    (hh : ∀ z, 0 ≤ z → 0 ≤ h z ∧ ENNReal.ofReal (h z) = resU Q X β f z) :
    Supermartingale (fun (t : ℝ≥0) ω => Real.exp (-β * (t : ℝ)) * h (Shared.refl y 0 X t ω)
      + lam * ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (-β * u + Shared.refl y 0 X u.toNNReal ω)) 𝓕 Q := by
  have hXL := hX.isSNLevy
  set U : ℝ≥0 → Ω → ℝ := fun t ω => Real.exp (-β * (t : ℝ)) * h (Shared.refl y 0 X t ω)
      + lam * ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (-β * u + Shared.refl y 0 X u.toNNReal ω)
    with hUdef
  have hUL := U_eq_L hXL β lam y hlam h f hh
  have hUt : ∀ t, U t = fun ω => (Lproc Q X β lam y f t ω).toReal := by
    intro t; funext ω
    rw [← (hUL t ω).2, ENNReal.toReal_ofReal (hUL t ω).1]
  have hL𝓕 : ∀ t, Measurable[𝓕 t] (Lproc Q X β lam y f t) := by
    intro t
    have hφ : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (lam * Real.exp (-(β * z.1) + z.2))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.mul measurable_fst).neg.add measurable_snd)))
    exact ((measurable_resU hXL β hf).comp (measurable_refl_past 𝓕 Q X hX y t)).const_mul _
      |>.add (measurable_runInt_past 𝓕 Q X hX y t hφ)
  have hLm : ∀ t, Measurable (Lproc Q X β lam y f t) := fun t => (hL𝓕 t).mono (𝓕.le t) le_rfl
  have hadp : Adapted 𝓕 U := fun t => by
    rw [hUt t]; exact ENNReal.measurable_toReal.comp (hL𝓕 t)
  have hL0 : ∫⁻ ω, Lproc Q X β lam y f 0 ω ∂Q = resU Q X β f y := by
    have : ∀ ω, Lproc Q X β lam y f 0 ω = resU Q X β f y := by
      intro ω
      unfold Lproc
      simp [reflY_zero hXL hy ω]
    simp only [this, lintegral_const, measure_univ, mul_one]
  have hfin0 : resU Q X β f y ≠ ⊤ := by
    rw [← (hh y hy).2]; exact ENNReal.ofReal_ne_top
  have hfinL : ∀ t, ∫⁻ ω, Lproc Q X β lam y f t ω ∂Q ≠ ⊤ := by
    intro t
    have h0 := super_core 𝓕 Q X hX β lam y hf hfl (show (0 : ℝ≥0) ≤ t from zero_le') (A := Set.univ) MeasurableSet.univ
    rw [Measure.restrict_univ, hL0] at h0
    exact ne_top_of_le_ne_top hfin0 h0
  have hint : ∀ t, Integrable (U t) Q := by
    intro t
    rw [hUt t]
    exact integrable_toReal_of_lintegral_ne_top (hLm t).aemeasurable (hfinL t)
  have hsetI : ∀ t (A : Set Ω), MeasurableSet A →
      ∫ ω in A, U t ω ∂Q = (∫⁻ ω in A, Lproc Q X β lam y f t ω ∂Q).toReal := by
    intro t A hA
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (hUL t ω).1)
      (hint t).aestronglyMeasurable.restrict]
    congr 1
    exact lintegral_congr fun ω => (hUL t ω).2
  have hsub : Submartingale (-U) 𝓕 Q := by
    refine submartingale_of_setIntegral_le (hadp.stronglyAdapted.neg) (fun t => (hint t).neg) ?_
    intro i j hij A hA
    have hAm : MeasurableSet A := 𝓕.le i A hA
    simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
    rw [hsetI j A hAm, hsetI i A hAm]
    refine ENNReal.toReal_mono ?_ (super_core 𝓕 Q X hX β lam y hf hfl hij hA)
    exact ne_top_of_le_ne_top (hfinL i) (setLIntegral_le_lintegral A _)
  have := hsub.neg
  simpa using this

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

noncomputable def wG (k : ℝ → ℝ≥0∞) (y : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (z.1 + max (y - z.1) 0)) * k (max (y - z.1) 0 - z.2)

lemma measurable_wG {k : ℝ → ℝ≥0∞} (hk : Measurable k) (y : ℝ) : Measurable (wG k y) :=
  (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_fst.add
    ((measurable_const.sub measurable_fst).max measurable_const)))).mul
    (hk.comp (((measurable_const.sub measurable_fst).max measurable_const).sub measurable_snd))

theorem resU_esscher {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) {rr : ℝ} (hQ : Shared.IsEsscher 𝓕 P Q X rr)
    (β : ℝ) (hp : 0 < β + rr) {k : ℝ → ℝ≥0∞} (hk : Measurable k) (y : ℝ) :
    resU Q X β (fun z => ENNReal.ofReal (Real.exp z) * k z) y =
      ∫⁻ w, ∫⁻ a, wG k y (a, w)
        ∂(expLaw (kap P X (β + rr))) ∂(((nuq (β + rr)).prod P).map (Ynr X)) := by
  have hXL := hX.isSNLevy
  have hXm := hXL.measurable
  have := nuq_finite hp
  have hGm := measurable_wG hk y
  have hpair : Measurable (fun p : ℝ × Ω => (supP X p, Ynr X p)) :=
    (measurable_supP hXL).prodMk (measurable_Ynr hXL)
  have hH : Measurable (fun p : ℝ × Ω => wG k y (supP X p, Ynr X p)) := hGm.comp hpair
  have hc : Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (-((β + rr) * r)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)
  have h1 : ∀ r ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(β * r))) *
      ∫⁻ ω, ENNReal.ofReal (Real.exp (Shared.refl y 0 X (Real.toNNReal r) ω)) *
        k (Shared.refl y 0 X (Real.toNNReal r) ω) ∂Q =
      ENNReal.ofReal (Real.exp (-((β + rr) * r))) * ∫⁻ ω, wG k y (supP X (r, ω), Ynr X (r, ω)) ∂P := by
    intro r hr
    have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
    have hY𝓕 := measurable_refl_past 𝓕 P X hX y (Real.toNNReal r)
    have hmeas : Measurable[𝓕 (Real.toNNReal r)] (fun ω =>
        ENNReal.ofReal (Real.exp (Shared.refl y 0 X (Real.toNNReal r) ω)) *
          k (Shared.refl y 0 X (Real.toNNReal r) ω)) :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hY𝓕)).mul (hk.comp hY𝓕)
    rw [esscher_lintegral hQ hXm (Real.toNNReal r) hmeas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    have hY := refl_eq_Yform hXL y (r, ω)
    have hcoe : ((Real.toNNReal r : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr0
    have hX' : X (Real.toNNReal r) ω = supP X (r, ω) + Ynr X (r, ω) := by unfold supP; ring
    simp only [essD, wG] at hY ⊢
    rw [hY, hcoe, hX']
    calc ENNReal.ofReal (Real.exp (-(β * r))) *
          (ENNReal.ofReal (Real.exp (supP X (r, ω) + Ynr X (r, ω) - rr * r)) *
            (ENNReal.ofReal (Real.exp (max (y - supP X (r, ω)) 0 - Ynr X (r, ω))) *
              k (max (y - supP X (r, ω)) 0 - Ynr X (r, ω))))
        = ENNReal.ofReal (Real.exp (-(β * r)) * Real.exp (supP X (r, ω) + Ynr X (r, ω) - rr * r) *
            Real.exp (max (y - supP X (r, ω)) 0 - Ynr X (r, ω))) *
              k (max (y - supP X (r, ω)) 0 - Ynr X (r, ω)) := by
          rw [ENNReal.ofReal_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le,
            ENNReal.ofReal_mul (Real.exp_pos _).le]
          ring
      _ = ENNReal.ofReal (Real.exp (-((β + rr) * r)) *
            Real.exp (supP X (r, ω) + max (y - supP X (r, ω)) 0)) *
              k (max (y - supP X (r, ω)) 0 - Ynr X (r, ω)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 3
          ring
      _ = _ := by rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
  calc resU Q X β (fun z => ENNReal.ofReal (Real.exp z) * k z) y
      = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((β + rr) * r))) *
          ∫⁻ ω, wG k y (supP X (r, ω), Ynr X (r, ω)) ∂P :=
        setLIntegral_congr_fun measurableSet_Ioi h1
    _ = ∫⁻ p, wG k y (supP X p, Ynr X p) ∂((nuq (β + rr)).prod P) := by
        rw [lintegral_prod _ hH.aemeasurable,
          lintegral_withDensity_eq_lintegral_mul _ hc hH.lintegral_prod_right']
        rfl
    _ = ∫⁻ z, wG k y z ∂(((nuq (β + rr)).prod P).map (fun p => (supP X p, Ynr X p))) :=
        (lintegral_map hGm hpair).symm
    _ = ∫⁻ z, wG k y z ∂((expLaw (kap P X (β + rr))).prod (((nuq (β + rr)).prod P).map (Ynr X))) := by
        rw [joint_law 𝓕 P X hX hp]
    _ = _ := lintegral_prod_symm _ hGm.aemeasurable

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

lemma lint_exp_tail {κ R u : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hRu : R ≤ u) :
    ∫⁻ x in Set.Ioc (0 : ℝ) u, (if R ≤ x then ENNReal.ofReal (κ * Real.exp (κ * x)) else 0) =
      ENNReal.ofReal (Real.exp (κ * u) - Real.exp (κ * R)) := by
  have hcont : Continuous (fun x : ℝ => κ * Real.exp (κ * x)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hind : (fun x : ℝ => if R ≤ x then ENNReal.ofReal (κ * Real.exp (κ * x)) else 0) =
      (Set.Ici R).indicator (fun x => ENNReal.ofReal (κ * Real.exp (κ * x))) := by
    funext x; simp only [Set.indicator, Set.mem_Ici]
  rw [hind, setLIntegral_indicator measurableSet_Ici, Set.inter_comm]
  have hset : ∫⁻ x in Set.Ioc (0 : ℝ) u ∩ Set.Ici R, ENNReal.ofReal (κ * Real.exp (κ * x)) =
      ∫⁻ x in Set.Ioc R u, ENNReal.ofReal (κ * Real.exp (κ * x)) := by
    rcases hR.eq_or_lt with h0 | hpos
    · subst h0
      congr 2
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
      constructor
      · rintro ⟨h1, -⟩; exact h1
      · rintro h1; exact ⟨h1, h1.1.le⟩
    · have he : Set.Ioc (0 : ℝ) u ∩ Set.Ici R = Set.Icc R u := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        constructor
        · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
      rw [he]
      exact setLIntegral_congr Ioc_ae_eq_Icc.symm
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal
    ((hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (ae_of_all _ fun x => mul_nonneg hκ (Real.exp_pos _).le),
    ← intervalIntegral.integral_of_le hRu]
  congr 1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.exp (κ * x))
    (fun x _ => by
      have h := ((hasDerivAt_id x).const_mul κ).exp
      simp only [id, mul_one] at h
      rw [mul_comm] at h
      exact h)
    (hcont.intervalIntegrable _ _)

noncomputable def gR {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (κ x : ℝ) (p : ℝ × Ω) : ℝ≥0∞ :=
  if -Ynr X p ≤ x then ENNReal.ofReal (Real.exp (κ * Ynr X p)) else 0

theorem rho_le_enn {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (Real.exp (kap P X q * u)) * Gq P X q u =
      (∫⁻ x in Set.Ioc (0 : ℝ) u, ENNReal.ofReal (kap P X q * Real.exp (kap P X q * x)) *
        Gq P X q x) + ((nuq q).prod P) {p | -Ynr X p ≤ u} := by
  have hXL := hX.isSNLevy
  have := nuq_finite hq
  have hκ : 0 < kap P X q := kap_pos 𝓕 P X hX hq
  have hY := measurable_Ynr hXL
  have hgR : Measurable (fun z : ℝ × (ℝ × Ω) => gR X (kap P X q) z.1 z.2) :=
    Measurable.ite (measurableSet_le (hY.comp measurable_snd).neg measurable_fst)
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hY.comp measurable_snd)))) measurable_const
  have hk : Measurable (fun x : ℝ => ENNReal.ofReal (kap P X q * Real.exp (kap P X q * x))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
  have hφ : Measurable (fun z : ℝ × (ℝ × Ω) =>
      ENNReal.ofReal (kap P X q * Real.exp (kap P X q * z.1)) * gR X (kap P X q) z.1 z.2) :=
    (hk.comp measurable_fst).mul hgR
  have hG : ∀ x, Gq P X q x = ∫⁻ p, gR X (kap P X q) x p ∂((nuq q).prod P) := fun x => rfl
  have hswap : (∫⁻ x in Set.Ioc (0 : ℝ) u, ∫⁻ p,
      ENNReal.ofReal (kap P X q * Real.exp (kap P X q * x)) * gR X (kap P X q) x p
        ∂((nuq q).prod P)) =
      ∫⁻ p, (∫⁻ x in Set.Ioc (0 : ℝ) u,
        ENNReal.ofReal (kap P X q * Real.exp (kap P X q * x)) * gR X (kap P X q) x p)
          ∂((nuq q).prod P) :=
    lintegral_lintegral_swap (by exact hφ.aemeasurable)
  have hset : ((nuq q).prod P) {p | -Ynr X p ≤ u} =
      ∫⁻ p, (if -Ynr X p ≤ u then 1 else 0) ∂((nuq q).prod P) := by
    have hmS : MeasurableSet {p : ℝ × Ω | -Ynr X p ≤ u} := measurableSet_le hY.neg measurable_const
    rw [← lintegral_indicator_one hmS]
    congr 1
  have hin : ∀ x, ENNReal.ofReal (kap P X q * Real.exp (kap P X q * x)) * Gq P X q x =
      ∫⁻ p, ENNReal.ofReal (kap P X q * Real.exp (kap P X q * x)) * gR X (kap P X q) x p
        ∂((nuq q).prod P) := by
    intro x; rw [hG, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hInm : Measurable (fun p : ℝ × Ω => ∫⁻ x in Set.Ioc (0 : ℝ) u,
      ENNReal.ofReal (kap P X q * Real.exp (kap P X q * x)) * gR X (kap P X q) x p) :=
    (hφ.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  simp_rw [hin]
  rw [hswap, hset, hG u, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left hInm]
  refine lintegral_congr fun p => ?_
  have hR0 : 0 ≤ -Ynr X p := by have := Ynr_nonpos hXL p; linarith
  by_cases hRu : -Ynr X p ≤ u
  · have hrw : ∀ x, ENNReal.ofReal (kap P X q * Real.exp (kap P X q * x)) * gR X (kap P X q) x p =
        ENNReal.ofReal (Real.exp (kap P X q * Ynr X p)) *
          (if -Ynr X p ≤ x then ENNReal.ofReal (kap P X q * Real.exp (kap P X q * x)) else 0) := by
      intro x; unfold gR; split_ifs <;> simp [mul_comm]
    simp_rw [hrw]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_exp_tail hκ.le hR0 hRu]
    unfold gR
    simp only [hRu, if_true]
    have hnn : 0 ≤ Real.exp (kap P X q * Ynr X p) *
        (Real.exp (kap P X q * u) - Real.exp (kap P X q * -Ynr X p)) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left hRu hκ.le)))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hnn zero_le_one]
    congr 1
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have h0 : kap P X q * Ynr X p + kap P X q * -Ynr X p = 0 := by ring
    rw [h0, Real.exp_zero]
    ring_nf
  · have hz : ∫⁻ x in Set.Ioc (0 : ℝ) u,
        ENNReal.ofReal (kap P X q * Real.exp (kap P X q * x)) * gR X (kap P X q) x p = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) (fun x hx => by
        have : ¬ (-Ynr X p ≤ x) := fun h => hRu (h.trans hx.2)
        simp [gR, this])]
      exact lintegral_zero
    rw [hz]
    unfold gR
    simp [hRu]

end Avram2004.Markov92562e40


