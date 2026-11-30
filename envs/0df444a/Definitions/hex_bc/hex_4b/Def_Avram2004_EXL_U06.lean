-- Prove2me | Definitions.hex_bc.hex_4b.Def_Avram2004_EXL_U06
-- name    : Avram2004_EXL_U06
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:23:00.454679+00:00
-- url     : https://prove2.me/theorems/bc4bc3df-60aa-4103-82c9-cff1f081fe8c
-- title:
--   Spectrally negative Lévy library, unit 06
-- statement:
--   Unit 06 of the supporting library for the exit-problem results of Avram, Kyprianou and Pistorius (2004) on spectrally negative Lévy processes $X$. Together the units establish: the strong Markov property of $X$ at stopping times; the Wiener–Hopf factorisation, i.e. the joint law of the running supremum $S_{e_q}$ and the reflected value $S_{e_q}-X_{e_q}$ at an independent exponential time $e_q$; the Laplace exponent $\psi$ and its right inverse $\Phi(q)$; the existence and uniqueness of the $q$-scale function $W^{(q)}$ characterised by $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx = 1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$; and first-passage and reflected-exit times as stopping times.
--
--   This unit contains only definitions and auxiliary lemmas used by later results; it states no theorem of the paper by itself.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Ann. Appl. Probab. 14(1), 215-238; https://arxiv.org/abs/math/0402034

import Definitions.hex_d3.hex_07.Def_Avram2004_EXL_U05B
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Filter Topology

namespace Avram2004.Markov92562e40

open Filter Topology Set

lemma Gq_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (q : ℝ)
    {x y : ℝ} (hxy : x ≤ y) : Gq P X q x ≤ Gq P X q y := by
  unfold Gq
  refine lintegral_mono fun z => ?_
  by_cases h : -Ynr X z ≤ x
  · rw [if_pos h, if_pos (le_trans h hxy)]
  · rw [if_neg h]; exact bot_le

lemma Gq_pos_somewhere {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) : ∃ u0 : ℝ, 0 < u0 ∧ 0 < (Gq P X q u0).toReal := by
  have hXL := hX.isSNLevy
  haveI := nuq_finite hq
  have hY := measurable_Ynr hXL
  by_contra hcon
  push Not at hcon
  have hz : ∀ n : ℕ, Gq P X q ((n : ℝ) + 1) = 0 := by
    intro n
    have h1 := hcon ((n : ℝ) + 1) (by positivity)
    have h2 := (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h1 ENNReal.toReal_nonneg)
    exact h2.resolve_right (Gq_ne_top 𝓕 P X hX hq _)
  have hae : ∀ n : ℕ, ∀ᵐ z ∂((nuq q).prod P),
      (if -Ynr X z ≤ (n : ℝ) + 1 then ENNReal.ofReal (Real.exp (kap P X q * Ynr X z)) else 0) = 0 := by
    intro n
    have hm : Measurable (fun z => if -Ynr X z ≤ (n : ℝ) + 1 then
        ENNReal.ofReal (Real.exp (kap P X q * Ynr X z)) else (0 : ℝ≥0∞)) :=
      Measurable.ite (measurableSet_le hY.neg measurable_const)
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hY)))
        measurable_const
    have := hz n
    unfold Gq at this
    exact (lintegral_eq_zero_iff hm).mp this
  rw [← ae_all_iff] at hae
  have hfalse : ∀ᵐ z ∂((nuq q).prod P), False := by
    filter_upwards [hae] with z hz'
    obtain ⟨n, hn⟩ := exists_nat_ge (-Ynr X z)
    have := hz' n
    rw [if_pos (by linarith)] at this
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' this
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
  have h1 : ((nuq q).prod P) univ = ENNReal.ofReal (1 / q) := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := P), mul_one, nuq_univ hq]
  rw [hfalse] at h1
  simp only [Measure.coe_zero, Pi.zero_apply] at h1
  have h2 := ENNReal.ofReal_eq_zero.mp h1.symm
  have h3 : 0 < 1 / q := by positivity
  linarith

lemma exists_Wq_ge {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) (M : ℝ) : ∃ u, 0 < u ∧ M ≤ Wq P X q u := by
  obtain ⟨u0, hu0, hg0⟩ := Gq_pos_somewhere 𝓕 P X hX hq
  have hκ := kap_pos 𝓕 P X hX hq
  set κ := kap P X q with hκdef
  set g0 := (Gq P X q u0).toReal with hg0def
  set u := max u0 (M / (κ * κ * g0)) with hu
  have hupos : 0 < u := lt_of_lt_of_le hu0 (le_max_left _ _)
  refine ⟨u, hupos, ?_⟩
  have hGu : g0 ≤ (Gq P X q u).toReal :=
    ENNReal.toReal_mono (Gq_ne_top 𝓕 P X hX hq u) (Gq_mono P X q (le_max_left _ _))
  have hWu : Wq P X q u = κ * Real.exp (κ * u) * (Gq P X q u).toReal := by
    unfold Wq; rw [if_neg (not_le.mpr hupos)]
  have hexp : κ * u + 1 ≤ Real.exp (κ * u) := Real.add_one_le_exp _
  have hpos : 0 < κ * κ * g0 := by positivity
  calc M = κ * κ * g0 * (M / (κ * κ * g0)) := by field_simp
    _ ≤ κ * κ * g0 * u := mul_le_mul_of_nonneg_left (le_max_right _ _) hpos.le
    _ ≤ κ * Real.exp (κ * u) * g0 := by nlinarith
    _ ≤ κ * Real.exp (κ * u) * (Gq P X q u).toReal :=
        mul_le_mul_of_nonneg_left hGu (by positivity)
    _ = Wq P X q u := hWu.symm

set_option maxHeartbeats 1000000 in

lemma ks_facts {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {p lam : ℝ} (hlam : 0 < lam) (hpl : lam < p) (hκ1 : 1 < kap P X p) :
    kap P X p * Gρ (((nuq p).prod P).map (Ynr X)) p (Canadized.kappaLow P X p lam) -
        (kap P X p - 1) * Zf (Shared.W P X 0 p) p (Canadized.kappaLow P X p lam) ≤
        -lam / (p - lam) ∧
      (kap P X p * Gρ (((nuq p).prod P).map (Ynr X)) p (Canadized.kappaLow P X p lam) -
        (kap P X p - 1) * Zf (Shared.W P X 0 p) p (Canadized.kappaLow P X p lam) <
        -lam / (p - lam) → Canadized.kappaLow P X p lam = 0) := by
  have hp : 0 < p := by linarith
  have hpl' : 0 < p - lam := by linarith
  have hXL := hX.isSNLevy
  haveI := nuq_finite hp
  have hWeq := W_eq_Wq 𝓕 P X hX hp
  have hsc := isScaleFun_Wq' 𝓕 P X hX hp
  have hW0 : ∀ x ≤ 0, Wq P X p x = 0 := hsc.2.1
  have hWi := W_integrableOn_Ioc_of_scale hsc
  have hκ0 : 0 < kap P X p := by linarith
  rw [hWeq]
  set κ := kap P X p with hκdef
  set ρ := ((nuq p).prod P).map (Ynr X) with hρ
  have hT : -lam / (p - lam) < 0 := div_neg_of_neg_of_pos (by linarith) hpl'
  have hks : Canadized.kappaLow P X p lam =
      sInf {x | 0 ≤ x ∧ (fun x => Zf (Wq P X p) p x - p * Wq P X p x) x ≤ -lam / (p - lam)} := by
    simp only [Canadized.kappaLow, Z_eq_Zf, hWeq]
  have hGW : ∀ u, 0 < u → Gρ ρ p u = Zf (Wq P X p) p u - p / κ * Wq P X p u :=
    fun u hu => Gρ_eq 𝓕 P X hX hp hu
  have hle1 : ∀ u, Gρ ρ p u ≤ 1 := by
    intro u; unfold Gρ
    have := mul_nonneg hp.le (ENNReal.toReal_nonneg (a := ρ {w | -w ≤ u}))
    linarith
  have key := kappa_facts (H := fun x => Zf (Wq P X p) p x - p * Wq P X p x)
    (Hr := fun u => κ * Gρ ρ p u - (κ - 1) * Zf (Wq P X p) p u) (T := -lam / (p - lam)) hks
    (by rw [Zf_le_zero hW0 p le_rfl, hW0 0 le_rfl]; linarith)
    (by
      intro u hu; rw [hGW u hu]; field_simp; ring)
    (fun u _ => (continuousWithinAt_const.mul (Gρ_rc p u)).sub
      (continuousWithinAt_const.mul (continuous_Zf hW0 hWi p).continuousWithinAt))
    ((continuous_Zf hW0 hWi p).continuousOn.sub (continuousOn_const.mul hsc.2.2.1))
    (by
      obtain ⟨u, hu, hWu⟩ := exists_Wq_ge 𝓕 P X hX hp
        ((1 - -lam / (p - lam)) * κ / ((κ - 1) * p))
      refine ⟨u, hu.le, ?_⟩
      have hc0 : 0 ≤ p - p / κ := by
        have : p / κ ≤ p := div_le_self hp.le hκ1.le
        linarith
      have hWu' : 1 - -lam / (p - lam) ≤ (p - p / κ) * Wq P X p u := by
        have h1 := mul_le_mul_of_nonneg_left hWu hc0
        have h2 : (p - p / κ) * ((1 - -lam / (p - lam)) * κ / ((κ - 1) * p)) =
            1 - -lam / (p - lam) := by
          have : κ - 1 ≠ 0 := by linarith
          field_simp
        linarith
      have hH : Zf (Wq P X p) p u - p * Wq P X p u = Gρ ρ p u - (p - p / κ) * Wq P X p u := by
        rw [hGW u hu]; ring
      rw [hH]
      linarith [hle1 u])
  exact ⟨key.2.1, key.2.2⟩

noncomputable def cCR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (p lam : ℝ) : ℝ :=
  -(lam + (p - lam) * (kap P X p * Gρ (((nuq p).prod P).map (Ynr X)) p
      (Canadized.kappaLow P X p lam) -
    (kap P X p - 1) * Zf (Shared.W P X 0 p) p (Canadized.kappaLow P X p lam))) /
    (p * kap P X p * ((((nuq p).prod P).map (Ynr X)) {w | -w ≤ 0}).toReal)

set_option maxHeartbeats 1000000 in

theorem resU_hCR {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) {r : ℝ} (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r)
    (hQ : Shared.IsEsscher 𝓕 P Q X r) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {y : ℝ} (hy : 0 ≤ y) :
    resU Q X (α + lam) (fun z => ENNReal.ofReal (Real.exp z) *
      kCR lam (α + lam + r) (Canadized.kappaLow P X (α + lam + r) lam)
        (cCR P X (α + lam + r) lam) z) y =
      ENNReal.ofReal (Canadized.hCR P X (α + lam + r) lam y) := by
  have hβ : 0 < α + lam := by linarith
  have hp : 0 < α + lam + r := by linarith
  have hXL := hX.isSNLevy
  have hκ1 : 1 < kap P X (α + lam + r) := by
    have h1 := kap_esscher hX hQ hψ hr hβ
    have h2 := kap_pos 𝓕 Q X (esscher_isSNLevyWrt hX hQ) hβ
    linarith
  haveI := nuq_finite hp
  rw [resU_esscher 𝓕 P Q X hX hQ (α + lam) hp (measurable_kCR _ _ _ _) y]
  have hWeq := W_eq_Wq 𝓕 P X hX hp
  have hsc := isScaleFun_Wq' 𝓕 P X hX hp
  obtain ⟨h1, h2⟩ := ks_facts 𝓕 P X hX hlam (by linarith : lam < α + lam + r) hκ1
  have hW0 : ∀ x ≤ 0, Shared.W P X 0 (α + lam + r) x = 0 := by rw [hWeq]; exact hsc.2.1
  have hWc : ContinuousOn (Shared.W P X 0 (α + lam + r)) (Ioi 0) := by rw [hWeq]; exact hsc.2.2.1
  have hWi : ∀ b, IntegrableOn (Shared.W P X 0 (α + lam + r)) (Ioc 0 b) := by
    rw [hWeq]; exact W_integrableOn_Ioc_of_scale hsc
  have hGW : ∀ u, 0 < u → Gρ (((nuq (α + lam + r)).prod P).map (Ynr X)) (α + lam + r) u =
      Zf (Shared.W P X 0 (α + lam + r)) (α + lam + r) u -
        (α + lam + r) / kap P X (α + lam + r) * Shared.W P X 0 (α + lam + r) u := by
    rw [hWeq]; exact fun u hu => Gρ_eq 𝓕 P X hX hp hu
  rw [resolvent_value (c := cCR P X (α + lam + r) lam) hlam (by linarith) hκ1 (rhoP_univ hXL hp) (rhoP_pos hXL _) hW0 hWc hWi hGW
    h1 h2 rfl hy]
  unfold Canadized.hCR
  rw [Z_eq_Zf]

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Avram2004.Canadized in
set_option maxHeartbeats 1000000 in
theorem core_U_super {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hS : Shared.Standing P X) (r : ℝ) (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r)
    (hQ : Shared.IsEsscher 𝓕 P Q X r) (α : ℝ) (hα : 0 < α) (η : Ω → ℝ) (lam : ℝ)
    (hη : IsExpClock 𝓕 Q η lam) (p : ℝ) (hp : p = α + lam + r)
    (s x : ℝ) (hsx : x ≤ s) :
    Supermartingale (fun (t : ℝ≥0) ω => U P X α lam p s x t ω) 𝓕 Q := by
  subst hp
  have hlam : 0 < lam := hη.1
  have hXL := hX.isSNLevy
  have hXQ := esscher_isSNLevyWrt hX hQ
  have hp : 0 < α + lam + r := by linarith
  have hfm : Measurable (fun z => ENNReal.ofReal (Real.exp z) *
      kCR lam (α + lam + r) (kappaLow P X (α + lam + r) lam) (cCR P X (α + lam + r) lam) z) :=
    (ENNReal.measurable_ofReal.comp Real.measurable_exp).mul (measurable_kCR _ _ _ _)
  have hWeq := W_eq_Wq 𝓕 P X hX hp
  have hsc := isScaleFun_Wq' 𝓕 P X hX hp
  have hZ1 : ∀ z, 1 ≤ Shared.Z P X 0 (α + lam + r) z := by
    intro z
    rw [Z_eq_Zf]
    unfold Zf
    have : 0 ≤ ∫ u in Set.Iic z, Shared.W P X 0 (α + lam + r) u :=
      setIntegral_nonneg measurableSet_Iic (fun u _ => by rw [hWeq]; exact hsc.1 u)
    have := mul_nonneg hp.le this
    linarith
  have key := super_of_resolvent 𝓕 Q X hXQ (α + lam) lam (s - x) hlam.le (sub_nonneg.mpr hsx)
    (hCR P X (α + lam + r) lam) hfm
    (by
      intro z _
      rw [mul_comm lam, ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      unfold kCR
      exact le_add_right (le_add_right le_rfl))
    (by
      intro z hz
      refine ⟨?_, (resU_hCR 𝓕 P Q X hX hr hψ hQ hα hlam hz).symm⟩
      unfold hCR
      have h1 := hZ1 (kappaLow P X (α + lam + r) lam - z)
      have h2 : 0 < α + r := by linarith
      have : 0 ≤ (α + lam + r - lam) * Real.exp z * Shared.Z P X 0 (α + lam + r)
          (kappaLow P X (α + lam + r) lam - z) / (α + lam + r) := by
        apply div_nonneg _ hp.le
        apply mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (by linarith)
      have : 0 ≤ lam * Real.exp z / (α + lam + r) := by positivity
      linarith)
  have hU : (fun (t : ℝ≥0) ω => U P X α lam (α + lam + r) s x t ω) =
      (fun (t : ℝ≥0) ω => Real.exp (-(α + lam) * (t : ℝ)) *
        hCR P X (α + lam + r) lam (Shared.refl (s - x) 0 X t ω)
        + lam * ∫ u in (0 : ℝ)..(t : ℝ),
          Real.exp (-(α + lam) * u + Shared.refl (s - x) 0 X u.toNNReal ω)) := by
    funext t ω
    unfold U
    simp_rw [refl_sx hXL s x]
  rw [hU]
  exact key

end Avram2004.Markov92562e40


