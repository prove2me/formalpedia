-- Prove2me | solution 1 for Avram2004.Russian.expectation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:15:41.272567+00:00
-- url     : https://prove2.me/submissions/a9d9aecb-5714-4a56-873a-56b8a127402b

import Mathlib
import Definitions.hex_6b.hex_a6.Def_Avram2004_EXL_U08
import Definitions.hex_a7.hex_b2.Def_Avram2004_Russian_russianProblem
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Filter Topology

namespace Avram2004.Markov92562e40.L0

open Filter Topology Set Avram2004.Markov92562e40 Avram2004.Canadized Avram2004.Canadized.AV2

set_option maxHeartbeats 2000000 in
lemma ks_facts0 {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {p lam : ℝ} (hlam : 0 ≤ lam) (hpl : lam < p) (hκ1 : 1 < kap P X p) :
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
  have hT : -lam / (p - lam) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpl'.le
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

set_option maxHeartbeats 2000000 in
lemma resolvent_value0 {ρ : Measure ℝ} [IsFiniteMeasure ρ] {p lam κ ks c : ℝ} {W : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hpl : lam < p) (hκ : 1 < κ)
    (hρu : ρ univ = ENNReal.ofReal (1 / p)) (hρpos : ρ {w | 0 < w} = 0)
    (hW0 : ∀ x ≤ 0, W x = 0) (hWc : ContinuousOn W (Ioi 0)) (hWi : ∀ b, IntegrableOn W (Ioc 0 b))
    (hGW : ∀ u, 0 < u → Gρ ρ p u = Zf W p u - p / κ * W u)
    (hks1 : κ * Gρ ρ p ks - (κ - 1) * Zf W p ks ≤ -lam / (p - lam))
    (hks2 : κ * Gρ ρ p ks - (κ - 1) * Zf W p ks < -lam / (p - lam) → ks = 0)
    (hc : c = -(lam + (p - lam) * (κ * Gρ ρ p ks - (κ - 1) * Zf W p ks)) /
      (p * κ * (ρ {w | -w ≤ 0}).toReal))
    {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ w, ∫⁻ a, wG (kCR lam p ks c) y (a, w) ∂(expLaw κ) ∂ρ =
      ENNReal.ofReal ((p - lam) * Real.exp y * Zf W p (ks - y) / p + lam * Real.exp y / p) := by
  have hp : 0 < p := by linarith
  have hpl' : 0 < p - lam := by linarith
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ - 1 ≠ 0 := by linarith
  have hm0nn : 0 ≤ (ρ {w : ℝ | -w ≤ 0}).toReal := ENNReal.toReal_nonneg
  have hΔle : lam + (p - lam) * (κ * Gρ ρ p ks - (κ - 1) * Zf W p ks) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hks1 hpl'.le
    have h2 : (p - lam) * (-lam / (p - lam)) = -lam := by field_simp
    linarith
  have hcnn : 0 ≤ c := by
    rw [hc]; exact div_nonneg (by linarith) (by positivity)
  have hkey : lam + (p - lam) * (κ * Gρ ρ p ks - (κ - 1) * Zf W p ks) +
      p * κ * c * (ρ {w : ℝ | -w ≤ 0}).toReal = 0 := by
    by_cases hm : (ρ {w : ℝ | -w ≤ 0}).toReal = 0
    · have hc0 : c = 0 := by rw [hc, hm, mul_zero, div_zero]
      rw [hc0, mul_zero, zero_mul, add_zero]
      by_contra hne
      have hlt := lt_of_le_of_ne hΔle hne
      have hHlt : κ * Gρ ρ p ks - (κ - 1) * Zf W p ks < -lam / (p - lam) := by
        by_contra h
        push Not at h
        have h1 := mul_le_mul_of_nonneg_left h hpl'.le
        have h2 : (p - lam) * (-lam / (p - lam)) = -lam := by field_simp
        linarith
      have hks : ks = 0 := hks2 hHlt
      have hZ0 : Zf W p 0 = 1 := Zf_le_zero hW0 p le_rfl
      have hG0 : Gρ ρ p 0 = 1 := by unfold Gρ; rw [hm]; ring
      rw [hks, hZ0, hG0] at hHlt
      have : -lam / (p - lam) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpl'.le
      linarith
    · rw [hc]; field_simp; ring
  have hcm : c * (ρ {w : ℝ | -w ≤ 0}).toReal =
      -(lam + (p - lam) * (κ * Gρ ρ p ks - (κ - 1) * Zf W p ks)) / (p * κ) := by
    rw [eq_div_iff (by positivity)]; linear_combination hkey

  set g : ℝ → ℝ := fun a => κ * Real.exp (-(κ * a)) *
    (lam / p + (p - lam) / p * Gρ ρ p (ks - y + a)) with hg
  have hq : 0 ≤ (p - lam) / p := div_nonneg hpl'.le hp.le
  have hgnn : ∀ a, 0 ≤ g a := fun a => mul_nonneg (by positivity)
    (add_nonneg (by positivity) (mul_nonneg hq (Gρ_nonneg hρu hp _)))
  have hpt : EqOn (fun a => ENNReal.ofReal (κ * Real.exp (-(κ * a))) *
      ∫⁻ w, kCR lam p ks c (y - a - w) ∂ρ) (fun a => ENNReal.ofReal (g a)) (Ioo 0 y) := by
    intro a ha
    simp only
    rw [lint_kCR, rhoG_gt hρu hp, rho_eq_pos hρpos (by linarith [ha.2] : 0 < y - a), hρu,
      mul_zero, add_zero, show ks - (y - a) = ks - y + a by ring,
      ← ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_mul hpl'.le,
      ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg hpl'.le (div_nonneg (Gρ_nonneg hρu hp _) hp.le)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hg]
    ring
  have hanti : Antitone (fun a => lam / p + (p - lam) / p * Gρ ρ p (ks - y + a)) := by
    intro a b hab
    have := Gρ_antitone (ρ := ρ) hp.le (show ks - y + a ≤ ks - y + b by linarith)
    simp only
    nlinarith
  have hII : IntervalIntegrable g volume 0 y :=
    hanti.intervalIntegrable.continuousOn_mul
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg))).continuousOn
  have hgi : IntegrableOn g (Ioo 0 y) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp hII).mono_set Ioo_subset_Ioc_self

  have hW0' : ∀ x ≤ 0, (fun z => (p - lam) / p * W z) x = 0 := by
    intro x hx; simp only [hW0 x hx, mul_zero]
  have hWc' : ContinuousOn (fun z => (p - lam) / p * W z) (Ioi 0) := continuousOn_const.mul hWc
  have hWi' : ∀ b, IntegrableOn (fun z => (p - lam) / p * W z) (Ioc 0 b) :=
    fun b => (hWi b).const_mul _
  have hG' : ∀ u, u ≠ 0 → (fun u => lam / p + (p - lam) / p * Gρ ρ p u) u =
      Zf (fun z => (p - lam) / p * W z) p u - p / κ * (fun z => (p - lam) / p * W z) u := by
    intro u hu
    simp only
    rw [Zf_smul]
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · rw [Gρ_neg hρpos hneg, Zf_le_zero hW0 p hneg.le, hW0 u hneg.le]
      field_simp; ring
    · rw [hGW u hpos]
      field_simp; ring
  have hgint := exp_G_identity hW0' hWc' hWi' p hκ0.ne' hG' (ks - y) y hy
  beta_reduce at hgint
  have hEF : Real.exp ((1 - κ) * y) = Real.exp y * Real.exp (-(κ * y)) := by
    rw [← Real.exp_add]; ring_nf
  set C := κ * Real.exp ((1 - κ) * y) / (κ - 1) with hC
  have hCnn : 0 ≤ C := div_nonneg (by positivity) (by linarith)
  have hB : 0 ≤ lam * (1 / p) + (p - lam) * (Gρ ρ p ks / p) + c * (ρ {w : ℝ | -w ≤ 0}).toReal :=
    add_nonneg (add_nonneg (by positivity)
      (mul_nonneg hpl'.le (div_nonneg (Gρ_nonneg hρu hp _) hp.le))) (mul_nonneg hcnn hm0nn)
  have hIg : 0 ≤ ∫ a in Ioo 0 y, g a := setIntegral_nonneg measurableSet_Ioo (fun a _ => hgnn a)
  have hR : Real.exp y * (∫ a in Ioo 0 y, g a) + C * (lam * (1 / p) + (p - lam) * (Gρ ρ p ks / p)
      + c * (ρ {w : ℝ | -w ≤ 0}).toReal) =
      (p - lam) * Real.exp y * Zf W p (ks - y) / p + lam * Real.exp y / p := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy, hgint, Zf_smul,
      Zf_smul, show ks - y + y = ks by ring, hcm, hC, hEF]
    field_simp
    ring
  have hneg : ∫⁻ w, kCR lam p ks c (-w) ∂ρ = ∫⁻ w, kCR lam p ks c (0 - w) ∂ρ := by simp
  rw [lint_wG_split hκ (measurable_kCR lam p ks c) hy ρ, hneg, lint_kCR, rhoG_gt hρu hp,
    rho_eq_zero hρpos, hρu, sub_zero, setLIntegral_congr_fun measurableSet_Ioo hpt,
    ← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hgnn), ← hR,
    ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hIg) (mul_nonneg hCnn hB),
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hCnn,
    ENNReal.ofReal_add (add_nonneg (by positivity)
      (mul_nonneg hpl'.le (div_nonneg (Gρ_nonneg hρu hp _) hp.le))) (mul_nonneg hcnn hm0nn),
    ENNReal.ofReal_add (by positivity)
      (mul_nonneg hpl'.le (div_nonneg (Gρ_nonneg hρu hp _) hp.le)),
    ENNReal.ofReal_mul hlam, ENNReal.ofReal_mul hpl'.le, ENNReal.ofReal_mul hcnn]

set_option maxHeartbeats 2000000 in
theorem resU_hCR0 {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) {r : ℝ} (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r)
    (hQ : Shared.IsEsscher 𝓕 P Q X r) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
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
  obtain ⟨h1, h2⟩ := ks_facts0 𝓕 P X hX hlam (by linarith : lam < α + lam + r) hκ1
  have hW0 : ∀ x ≤ 0, Shared.W P X 0 (α + lam + r) x = 0 := by rw [hWeq]; exact hsc.2.1
  have hWc : ContinuousOn (Shared.W P X 0 (α + lam + r)) (Ioi 0) := by rw [hWeq]; exact hsc.2.2.1
  have hWi : ∀ b, IntegrableOn (Shared.W P X 0 (α + lam + r)) (Ioc 0 b) := by
    rw [hWeq]; exact W_integrableOn_Ioc_of_scale hsc
  have hGW : ∀ u, 0 < u → Gρ (((nuq (α + lam + r)).prod P).map (Ynr X)) (α + lam + r) u =
      Zf (Shared.W P X 0 (α + lam + r)) (α + lam + r) u -
        (α + lam + r) / kap P X (α + lam + r) * Shared.W P X 0 (α + lam + r) u := by
    rw [hWeq]; exact fun u hu => Gρ_eq 𝓕 P X hX hp hu
  rw [resolvent_value0 (c := cCR P X (α + lam + r) lam) hlam (by linarith) hκ1 (rhoP_univ hXL hp) (rhoP_pos hXL _) hW0 hWc hWi hGW
    h1 h2 rfl hy]
  unfold Canadized.hCR
  rw [Z_eq_Zf]

set_option maxHeartbeats 2000000 in
theorem core_U_super0 {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hS : Shared.Standing P X) (r : ℝ) (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r)
    (hQ : Shared.IsEsscher 𝓕 P Q X r) (α : ℝ) (hα : 0 < α) (lam : ℝ) (hlam : 0 ≤ lam) (p : ℝ) (hp : p = α + lam + r)
    (s x : ℝ) (hsx : x ≤ s) :
    Supermartingale (fun (t : ℝ≥0) ω => U P X α lam p s x t ω) 𝓕 Q := by
  subst hp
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
  have key := super_of_resolvent 𝓕 Q X hXQ (α + lam) lam (s - x) hlam (sub_nonneg.mpr hsx)
    (hCR P X (α + lam + r) lam) hfm
    (by
      intro z _
      rw [mul_comm lam, ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      unfold kCR
      exact le_add_right (le_add_right le_rfl))
    (by
      intro z hz
      refine ⟨?_, (resU_hCR0 𝓕 P Q X hX hr hψ hQ hα hlam hz).symm⟩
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

set_option maxHeartbeats 2000000 in
theorem value_le0 {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hL : Shared.IsSNLevy P X) (α lam p : ℝ) (hlam : 0 ≤ lam) (z : ℝ) (hz : 0 ≤ z)
    (hsup : Supermartingale (fun (t : ℝ≥0) ω => U P X α lam p 0 (-z) t ω) 𝓕 Q)
    (hge : ∀ y : ℝ, 0 ≤ y → Real.exp y ≤ hCR P X p lam y)
    (τ : Ω → WithTop ℝ≥0) (hτ : τ ∈ Admissible 𝓕 Q) :
    ∫⁻ ω, (payoffAt (α + lam) (Shared.refl 0 (-z) X) τ ω
        + ENNReal.ofReal lam * runIntegral (α + lam) (Shared.refl 0 (-z) X) τ ω) ∂Q ≤
      ENNReal.ofReal (hCR P X p lam z) := by
  let σ : ℕ → Ω → ℝ≥0 := fun n ω => grid n (gridIdx n (τ ω))
  have hstep : ∀ n, Integrable (fun ω => U P X α lam p 0 (-z) (σ n ω) ω) Q ∧
      ∫ ω, U P X α lam p 0 (-z) (σ n ω) ω ∂Q ≤ hCR P X p lam z := by
    intro n
    let V : ℕ → Ω → ℝ := fun k ω => -U P X α lam p 0 (-z) (grid n k) ω
    have hneg := hsup.neg
    have hsub : Submartingale V (gridFilt 𝓕 n) Q :=
      ⟨fun k => hneg.1 (grid n k), fun i j hij => hneg.2.1 (grid n i) (grid n j) (grid_mono n hij),
        fun k => hneg.2.2 (grid n k)⟩
    have hπ := gridIdx_stopping 𝓕 τ hτ.1 n
    have hbdd : ∀ ω, ((gridIdx n (τ ω) : ℕ) : WithTop ℕ) ≤ ((⌈(n : ℝ≥0) * 2 ^ n⌉₊ : ℕ) : WithTop ℕ) :=
      fun ω => by exact_mod_cast gridIdx_le n (τ ω)
    have hmono : ∫ ω, stoppedValue V (fun _ => ((0 : ℕ) : WithTop ℕ)) ω ∂Q ≤
        ∫ ω, stoppedValue V (fun ω => ((gridIdx n (τ ω) : ℕ) : WithTop ℕ)) ω ∂Q :=
      hsub.expected_stoppedValue_mono (isStoppingTime_const (gridFilt 𝓕 n) 0) hπ
        (fun ω => WithTop.coe_le_coe.2 (Nat.zero_le _)) hbdd
    have hint := integrable_stoppedValue ℕ hπ (fun k => hsub.2.2 k) hbdd
    have e1 : stoppedValue V (fun _ => ((0 : ℕ) : WithTop ℕ)) = fun _ => -hCR P X p lam z := by
      funext ω
      have hg0 : grid n 0 = 0 := by simp [grid]
      simp only [stoppedValue, V, untopA_cast, hg0]
      rw [U_zero hL α lam p z hz ω]
    have e2 : stoppedValue V (fun ω => ((gridIdx n (τ ω) : ℕ) : WithTop ℕ)) =
        fun ω => -U P X α lam p 0 (-z) (σ n ω) ω := by
      funext ω
      simp only [stoppedValue, V, untopA_cast, σ]
    rw [e1, e2] at hmono
    rw [e2] at hint
    have hint' : Integrable (fun ω => U P X α lam p 0 (-z) (σ n ω) ω) Q := by
      simpa using hint.neg
    refine ⟨hint', ?_⟩
    beta_reduce at hmono
    rw [integral_neg, integral_const, probReal_univ, one_smul, integral_neg] at hmono
    linarith
  have hptw : ∀ᵐ ω ∂Q, payoffAt (α + lam) (Shared.refl 0 (-z) X) τ ω
      + ENNReal.ofReal lam * runIntegral (α + lam) (Shared.refl 0 (-z) X) τ ω ≤
      liminf (fun n => ENNReal.ofReal (U P X α lam p 0 (-z) (σ n ω) ω)) atTop := by
    filter_upwards [hτ.2] with ω hω
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hω
    rw [payoffAt_some _ _ τ ω T hT.symm, runIntegral_some hL 0 (-z) ω _ τ T hT.symm]
    have hev : ∀ᶠ n in atTop, σ n ω = grid n ⌈T * 2 ^ n⌉₊ := by
      obtain ⟨N, hN⟩ := exists_nat_ge T
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [σ, gridIdx, ← hT, Shared.stopAt]
      rw [min_eq_right (hN.trans (by exact_mod_cast hn))]
    have hσlim : Tendsto (fun n => σ n ω) atTop (𝓝[≥] T) :=
      (grid_tendsto T).congr' (hev.mono fun n hn => hn.symm)
    have hc : ContinuousWithinAt
        (fun t : ℝ≥0 => Real.exp (-(α + lam) * (t : ℝ) + Shared.refl 0 (-z) X t ω)) (Set.Ici T) T :=
      Real.continuous_exp.continuousAt.comp_continuousWithinAt
        ((continuousWithinAt_const.mul NNReal.continuous_coe.continuousWithinAt).add
          (refl_rc hL 0 (-z) ω T))
    have hg := ((ENNReal.continuous_ofReal.tendsto _).comp (hc.tendsto.comp hσlim)).add
      (tendsto_const_nhds (x := ENNReal.ofReal lam * ENNReal.ofReal (∫ u in (0 : ℝ)..(T : ℝ),
        Real.exp (-(α + lam) * u + Shared.refl 0 (-z) X u.toNNReal ω))))
    rw [← hg.liminf_eq]
    exact Filter.liminf_le_liminf (hev.mono fun n hn =>
      U_ge hL α lam p hlam hge 0 (-z) ω T (σ n ω) (by rw [hn]; exact grid_ceil_ge n T))
  calc ∫⁻ ω, (payoffAt (α + lam) (Shared.refl 0 (-z) X) τ ω
        + ENNReal.ofReal lam * runIntegral (α + lam) (Shared.refl 0 (-z) X) τ ω) ∂Q
      ≤ ∫⁻ ω, liminf (fun n => ENNReal.ofReal (U P X α lam p 0 (-z) (σ n ω) ω)) atTop ∂Q :=
        lintegral_mono_ae hptw
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (U P X α lam p 0 (-z) (σ n ω) ω) ∂Q) atTop :=
        lintegral_liminf_le' (fun n => (hstep n).1.aemeasurable.ennreal_ofReal)
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (hCR P X p lam z)) atTop := by
        refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hstep n).1
          (Filter.Eventually.of_forall fun ω => U_nonneg hL α lam p hlam hge 0 (-z) ω _)]
        exact ENNReal.ofReal_le_ofReal (hstep n).2
    _ = ENNReal.ofReal (hCR P X p lam z) := liminf_const _

set_option maxHeartbeats 2000000 in
theorem hIF0 {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hS : Shared.Standing P X) (r : ℝ) (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r)
    (hQ : Shared.IsEsscher 𝓕 P Q X r) (α : ℝ) (hα : 0 < α) (lam : ℝ) (hlam : 0 ≤ lam) (p : ℝ) (hp : p = α + lam + r)
    (z : ℝ) (hz : 0 ≤ z) :
    hCR P X p lam z =
        Real.exp z + (p - lam) * Real.exp z * ∫ y in (0 : ℝ)..(kappaLow P X p lam - z), Shared.W P X 0 p y ∧
      Real.exp z ≤ hCR P X p lam z := by
  have hp0 : 0 < p := by rw [hp]; linarith
  have hpl : 0 ≤ p - lam := by rw [hp]; linarith
  set Wf := Shared.scaleFun (Shared.tilt P X 0) p with hWfdef
  have hWeq : Shared.W P X 0 p = Wf := by
    funext x; simp [Shared.W, Shared.scaleFunExt, hp0.le, hWfdef]
  obtain ⟨hW0, hWz⟩ := Avram2004.H48e.scaleFun_props (Shared.tilt P X 0) p
  set x := kappaLow P X p lam - z with hx
  have hI : ∫ y in (0 : ℝ)..x, Shared.W P X 0 p y = ∫ y in Set.Ioc 0 x, Wf y := by
    rw [hWeq]; exact Avram2004.H48e.interval_eq_Ioc Wf hWz x
  have hZ : Shared.Z P X 0 p x = 1 + p * ∫ y in Set.Ioc 0 x, Wf y := by
    have : Shared.Z P X 0 p x = 1 + p * ∫ y in Set.Iic x, Shared.W P X 0 p y := rfl
    rw [this, hWeq, Avram2004.H48e.Iic_eq_interval Wf hWz x]
  have hnn : 0 ≤ ∫ y in Set.Ioc 0 x, Wf y := setIntegral_nonneg measurableSet_Ioc (fun y _ => hW0 y)
  have hh : hCR P X p lam z = Real.exp z + (p - lam) * Real.exp z * ∫ y in Set.Ioc 0 x, Wf y := by
    unfold hCR
    rw [← hx, hZ]
    field_simp
    ring
  refine ⟨by rw [hh, hI], ?_⟩
  rw [hh]
  have : 0 ≤ (p - lam) * Real.exp z * ∫ y in Set.Ioc 0 x, Wf y :=
    mul_nonneg (mul_nonneg hpl (Real.exp_pos z).le) hnn
  linarith

set_option maxHeartbeats 2000000 in
lemma sm_cCR_zero0 {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {p lam : ℝ} (hlam : 0 ≤ lam) (hpl : lam < p) (hκ1 : 1 < kap P X p)
    (hpos : 0 < kappaLow P X p lam) : cCR P X p lam = 0 := by
  obtain ⟨h1, h2⟩ := ks_facts0 𝓕 P X hX hlam hpl hκ1
  have heq := le_antisymm h1 (not_lt.1 fun h => hpos.ne' (h2 h))
  unfold cCR
  rw [heq]
  have hne : p - lam ≠ 0 := by linarith
  have : lam + (p - lam) * (-lam / (p - lam)) = 0 := by field_simp; ring
  rw [this, neg_zero, zero_div]

set_option maxHeartbeats 2000000 in
theorem attain_CR0 {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) {r : ℝ} (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r)
    (hQ : Shared.IsEsscher 𝓕 P Q X r) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    {z : ℝ} (hz : 0 ≤ z) (hpos : 0 < kappaLow P X (α + lam + r) lam) :
    ENNReal.ofReal (hCR P X (α + lam + r) lam z) ≤
      ∫⁻ ω, (payoffAt (α + lam) (Shared.refl 0 (-z) X)
          (Shared.tau 0 (-z) X (kappaLow P X (α + lam + r) lam)) ω
        + ENNReal.ofReal lam * runIntegral (α + lam) (Shared.refl 0 (-z) X)
          (Shared.tau 0 (-z) X (kappaLow P X (α + lam + r) lam)) ω) ∂Q := by
  have hXL := hX.isSNLevy
  have hXQ := esscher_isSNLevyWrt hX hQ
  have hXQL := hXQ.isSNLevy
  have hβ : 0 < α + lam := by linarith
  have hp : 0 < α + lam + r := by linarith
  have hκ1 : 1 < kap P X (α + lam + r) := by
    have h1 := kap_esscher hX hQ hψ hr hβ
    have h2 := kap_pos 𝓕 Q X hXQ hβ
    linarith
  set p := α + lam + r with hpdef
  set β := α + lam with hβdef
  set κ := kappaLow P X p lam with hκdef
  set τ := Shared.tau 0 (-z) X κ with hτdef
  set T := finT τ with hTdef
  set A : Set Ω := {ω | τ ω ≠ ⊤} with hAdef
  have hc0 : cCR P X p lam = 0 := sm_cCR_zero0 𝓕 P X hX hlam (by linarith) hκ1 hpos
  set f : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp y) * kCR lam p κ (cCR P X p lam) y
    with hfdef
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp Real.measurable_exp).mul (measurable_kCR _ _ _ _)
  have hfY : ∀ y, y < κ → f y = ENNReal.ofReal lam * ENNReal.ofReal (Real.exp y) := by
    intro y hy
    simp only [hfdef, kCR, hc0, ENNReal.ofReal_zero, ite_self, add_zero, if_neg (not_lt.2 hy.le)]
    rw [mul_comm]
  have hres : ∀ y, 0 ≤ y → resU Q X β f y = ENNReal.ofReal (hCR P X p lam y) :=
    fun y hy => resU_hCR0 𝓕 P Q X hX hr hψ hQ hα hlam hy
  have hhCR : ∀ y, κ ≤ y → hCR P X p lam y = Real.exp y := by
    intro y hy
    unfold hCR
    rw [Canadized.AsmCR.Z_nonpos P X p (κ - y) hp.le (by linarith)]
    field_simp
    ring
  have hτst : IsStoppingTime 𝓕 τ := Canadized.AV1.tau_isStoppingTime 𝓕 P X hX z κ
  have hfin : ∀ᵐ ω ∂Q, τ ω ≠ ⊤ := Canadized.AV1.tau_ae_finite 𝓕 P Q X hX r hQ z κ
  have hQA : Q.restrict A = Q := Measure.restrict_eq_self_of_ae_mem hfin
  have hYeq : ∀ t ω, Shared.refl 0 (-z) X t ω = Shared.refl z 0 X t ω := by
    intro t ω
    rw [refl_sx hXL 0 (-z) t ω, sub_neg_eq_add, zero_add]
  have hT : Measurable T := measurable_finT 𝓕 τ hτst
  have hTr : Measurable (fun ω => (T ω : ℝ)) := measurable_coe_nnreal_real.comp hT
  have hc : Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (-(β * r)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)
  have hG2 : Measurable (fun q : Ω × ℝ => ENNReal.ofReal (Real.exp (-(β * q.2))) *
      f (Shared.refl z 0 X (Real.toNNReal q.2) q.1)) :=
    (hc.comp measurable_snd).mul ((hf.comp (measurable_reflY hXL)).comp
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
  set g : Ω → ℝ → ℝ≥0∞ := fun ω s => ENNReal.ofReal (Real.exp (-(β * s))) *
      f (Shared.refl z 0 X (Real.toNNReal s) ω) with hgdef

  have hstep1 : ENNReal.ofReal (hCR P X p lam z) =
      ∫⁻ ω in A, (∫⁻ s in Set.Ioi (0 : ℝ), g ω s) ∂Q := by
    rw [hQA, ← hres z hz]
    unfold resU
    have : ∀ s : ℝ, ENNReal.ofReal (Real.exp (-(β * s))) *
        ∫⁻ ω, f (Shared.refl z 0 X (Real.toNNReal s) ω) ∂Q = ∫⁻ ω, g ω s ∂Q := by
      intro s
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [this]
    exact lintegral_lintegral_swap ((hG2.comp measurable_swap).aemeasurable)

  have hI2m : Measurable (fun ω => ∫⁻ s in Set.Ioi (T ω : ℝ), g ω s) := by
    have hJ : Measurable (fun q : Ω × ℝ =>
        (Set.Ioi (T q.1 : ℝ)).indicator (fun s => g q.1 s) q.2) := by
      have : (fun q : Ω × ℝ => (Set.Ioi (T q.1 : ℝ)).indicator (fun s => g q.1 s) q.2) =
          fun q => if (T q.1 : ℝ) < q.2 then g q.1 q.2 else 0 := by
        funext q; simp only [Set.indicator, Set.mem_Ioi]
      rw [this]
      exact Measurable.ite (measurableSet_lt (hTr.comp measurable_fst) measurable_snd) hG2
        measurable_const
    convert hJ.lintegral_prod_right' (ν := (volume : Measure ℝ)) using 1
    funext ω
    exact (lintegral_indicator measurableSet_Ioi _).symm
  have hAm : MeasurableSet A := by
    have : A = ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [hAdef, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hne
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
        obtain ⟨n, hn⟩ := exists_nat_ge r
        exact ⟨n, by rw [← hr]; exact WithTop.coe_le_coe.2 hn⟩
      · rintro ⟨n, hn⟩ h; rw [h] at hn; exact absurd hn (not_le.2 (WithTop.coe_lt_top _))
    rw [this]
    exact MeasurableSet.iUnion fun n => 𝓕.le _ _ (hτst _)

  have hsplit : ∀ ω ∈ A, ∫⁻ s in Set.Ioi (0 : ℝ), g ω s =
      (∫⁻ s in Set.Ioc (0 : ℝ) (T ω), g ω s) + ∫⁻ s in Set.Ioi (T ω : ℝ), g ω s := by
    intro ω _
    rw [← Set.Ioc_union_Ioi_eq_Ioi (NNReal.coe_nonneg (T ω))]
    exact lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same

  have hI1 : ∀ ω ∈ A, ∫⁻ s in Set.Ioc (0 : ℝ) (T ω), g ω s ≤
      ENNReal.ofReal lam * runIntegral β (Shared.refl 0 (-z) X) τ ω := by
    intro ω hω
    have hτω := sm_coe_finT τ ω hω
    have hset : {t : ℝ | 0 < t ∧ (((t.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω)} =
        Set.Ioc 0 (T ω : ℝ) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
      rw [hτω, WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe]
    unfold runIntegral
    rw [hset, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (T ω : ℝ) := by
      rw [ae_iff]; simp
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hsT
    have hlt : s < (T ω : ℝ) := lt_of_le_of_ne hs.2 hsT
    have hlt' : ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) < τ ω := by
      rw [hτω, WithTop.coe_lt_coe, Real.toNNReal_lt_iff_lt_coe hs.1.le]
      exact hlt
    obtain ⟨-, hYk⟩ := sm_refl_lt z κ X ω _ hlt'
    rw [hYeq] at hYk
    simp only [hgdef]
    rw [hfY _ hYk, hYeq, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, neg_mul]
    apply le_of_eq
    ring

  have hI2 : ∫⁻ ω in A, (∫⁻ s in Set.Ioi (T ω : ℝ), g ω s) ∂Q =
      ∫⁻ ω in A, payoffAt β (Shared.refl 0 (-z) X) τ ω ∂Q := by
    rw [sm_resolvent 𝓕 Q X hXQ β z hf τ hτst]
    refine setLIntegral_congr_fun hAm fun ω hω => ?_
    have hτω := sm_coe_finT τ ω hω
    have hlev := sm_tau_level hXL z κ ω (T ω) hτω
    have hY0 := Canadized.AV2.refl_nonneg hXL 0 (-z) ω (T ω)
    rw [hYeq] at hlev hY0
    rw [hres _ hY0, hhCR _ hlev]
    simp only [payoffAt, hτω]
    rw [hYeq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul]
  calc ENNReal.ofReal (hCR P X p lam z)
      = ∫⁻ ω in A, (∫⁻ s in Set.Ioi (0 : ℝ), g ω s) ∂Q := hstep1
    _ = ∫⁻ ω in A, ((∫⁻ s in Set.Ioc (0 : ℝ) (T ω), g ω s) +
          ∫⁻ s in Set.Ioi (T ω : ℝ), g ω s) ∂Q :=
        setLIntegral_congr_fun hAm hsplit
    _ ≤ ∫⁻ ω in A, (ENNReal.ofReal lam * runIntegral β (Shared.refl 0 (-z) X) τ ω +
          ∫⁻ s in Set.Ioi (T ω : ℝ), g ω s) ∂Q :=
        setLIntegral_mono' hAm fun ω hω => add_le_add (hI1 ω hω) le_rfl
    _ = ∫⁻ ω in A, ENNReal.ofReal lam * runIntegral β (Shared.refl 0 (-z) X) τ ω ∂Q +
          ∫⁻ ω in A, (∫⁻ s in Set.Ioi (T ω : ℝ), g ω s) ∂Q := lintegral_add_right _ hI2m
    _ = ∫⁻ ω, ENNReal.ofReal lam * runIntegral β (Shared.refl 0 (-z) X) τ ω ∂Q +
          ∫⁻ ω, payoffAt β (Shared.refl 0 (-z) X) τ ω ∂Q := by rw [hI2, hQA]
    _ ≤ _ := by rw [add_comm]; exact le_lintegral_add _ _

end Avram2004.Markov92562e40.L0

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Avram2004.Russian.RU

open Avram2004 Avram2004.Canadized

lemma W_nonpos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (q x : ℝ) (hq : 0 ≤ q) (hx : x ≤ 0) : Shared.W P X 0 q x = 0 := by
  show Shared.scaleFunExt (Shared.tilt P X 0) q x = 0
  unfold Shared.scaleFunExt
  rw [if_pos hq]
  exact AsmCR.scaleFun_nonpos _ _ _ hx

lemma kappa_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (q : ℝ) (hq : 0 ≤ q) : kappaStar P X q = kappaLow P X q 0 := by
  unfold kappaStar kappaLow
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, neg_zero, zero_div, sub_nonpos]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hx
    push Not at hx
    rw [AsmCR.Z_nonpos P X q x hq hx.le, W_nonpos P X q x hq hx.le, mul_zero] at h
    norm_num at h
  · exact fun h => h.2

lemma uR_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (q z : ℝ) (hq : 0 < q) : uR P X q z = hCR P X q 0 z := by
  unfold uR hCR
  rw [kappa_eq P X q hq.le]
  field_simp
  ring

lemma rpayoff_eq {Ω : Type*} (α z : ℝ) (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    rpayoff α z X τ ω = payoffAt (α + 0) (Shared.refl 0 (-z) X) τ ω +
      ENNReal.ofReal 0 * runIntegral (α + 0) (Shared.refl 0 (-z) X) τ ω := by
  rw [ENNReal.ofReal_zero, zero_mul, add_zero, add_zero]
  unfold rpayoff payoffAt
  rfl

lemma rpayoff_tau_zero {Ω : Type*} (α z : ℝ) (hz : 0 ≤ z) (X : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (h0 : X 0 ω = 0) :
    rpayoff α z X (Shared.tau 0 (-z) X 0) ω = ENNReal.ofReal (Real.exp z) := by
  unfold rpayoff
  rw [AsmCR.tau_zero_level]
  show ENNReal.ofReal (Real.exp (-α * ((0 : ℝ≥0) : ℝ) + Shared.refl 0 (-z) X 0 ω)) = _
  rw [AsmCR.refl_at_zero z hz X ω h0]
  simp

theorem main {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hS : Shared.Standing P X) (r α q : ℝ) (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r)
    (hQ : Shared.IsEsscher 𝓕 P Q X r) (hα : 0 < α) (hq : q = α + r)
    (z : ℝ) (hz : 0 ≤ z) :
    valueR 𝓕 Q X α z = ENNReal.ofReal (uR P X q z) ∧
      IsStoppingTime 𝓕 (Shared.tau 0 (-z) X (kappaStar P X q)) ∧
      (∀ᵐ ω ∂Q, Shared.tau 0 (-z) X (kappaStar P X q) ω ≠ ⊤) ∧
      ∫⁻ ω, rpayoff α z X (Shared.tau 0 (-z) X (kappaStar P X q)) ω ∂Q = ENNReal.ofReal (uR P X q z) := by
  have hq' : q = α + 0 + r := by rw [hq]; ring
  have hp_pos : 0 < q := by linarith
  rw [kappa_eq P X q hp_pos.le, uR_eq P X q z hp_pos]
  have hlam : (0 : ℝ) ≤ 0 := le_rfl
  have hadm : Shared.tau 0 (-z) X (kappaLow P X q 0) ∈ Canadized.Admissible 𝓕 Q :=
    ⟨AV1.tau_isStoppingTime 𝓕 P X hX z _, AV1.tau_ae_finite 𝓕 P Q X hX r hQ z _⟩
  have hge : ∀ y : ℝ, 0 ≤ y → Real.exp y ≤ hCR P X q 0 y := fun y hy => by
    subst hq'
    exact (Markov92562e40.L0.hIF0 𝓕 P Q X hX hS r hr hψ hQ α hα 0 hlam _ rfl y hy).2
  have hsup : Supermartingale (fun (t : ℝ≥0) ω => U P X α 0 q 0 (-z) t ω) 𝓕 Q := by
    subst hq'
    exact Markov92562e40.L0.core_U_super0 𝓕 P Q X hX hS r hr hψ hQ α hα 0 hlam _ rfl
      0 (-z) (by linarith)
  have hbound : ∀ τ ∈ Canadized.Admissible 𝓕 Q, ∫⁻ ω, rpayoff α z X τ ω ∂Q ≤
      ENNReal.ofReal (hCR P X q 0 z) := by
    intro τ hτ
    simp_rw [rpayoff_eq]
    exact Markov92562e40.L0.value_le0 𝓕 P Q X hX.isSNLevy α 0 q hlam z hz hsup hge τ hτ
  have hval : ∫⁻ ω, rpayoff α z X (Shared.tau 0 (-z) X (kappaLow P X q 0)) ω ∂Q =
      ENNReal.ofReal (hCR P X q 0 z) := by
    rcases (AsmCR.kappa_nonneg P X q 0).eq_or_lt with h0 | hpos
    · have hh : hCR P X q 0 z = Real.exp z := by
        unfold hCR
        rw [← h0, zero_sub, AsmCR.Z_nonpos P X q (-z) hp_pos.le (by linarith)]
        field_simp
        ring
      rw [hh, ← h0]
      have : (fun ω => rpayoff α z X (Shared.tau 0 (-z) X 0) ω) =
          fun _ => ENNReal.ofReal (Real.exp z) := by
        funext ω
        exact rpayoff_tau_zero α z hz X ω (hX.isSNLevy.start_zero ω)
      rw [this, lintegral_const, measure_univ, mul_one]
    · refine le_antisymm (hbound _ hadm) ?_
      simp_rw [rpayoff_eq]
      subst hq'
      exact Markov92562e40.L0.attain_CR0 𝓕 P Q X hX hr hψ hQ hα hlam hz hpos
  refine ⟨le_antisymm ?_ ?_, hadm.1, hadm.2, hval⟩
  · refine iSup₂_le fun τ hτ => hbound τ ⟨hτ.1, hτ.2⟩
  · rw [← hval]
    exact le_iSup₂ (f := fun τ (_ : τ ∈ Russian.Admissible 𝓕 Q) => ∫⁻ ω, rpayoff α z X τ ω ∂Q)
      (Shared.tau 0 (-z) X (kappaLow P X q 0)) ⟨hadm.1, hadm.2⟩

end Avram2004.Russian.RU

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Avram2004.Russian.RU

open Avram2004 Avram2004.Canadized

theorem value_super {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hS : Shared.Standing P X) (r α q : ℝ) (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r)
    (hQ : Shared.IsEsscher 𝓕 P Q X r) (hα : 0 < α) (hq : q = α + r)
    (z : ℝ) (hz : 0 ≤ z) :
    Supermartingale (fun (t : ℝ≥0) ω => Real.exp (-α * (t : ℝ)) * uR P X q (Shared.refl 0 (-z) X t ω)) 𝓕 Q := by
  have hq' : q = α + 0 + r := by rw [hq]; ring
  have hp_pos : 0 < q := by linarith
  have hsup : Supermartingale (fun (t : ℝ≥0) ω => U P X α 0 q 0 (-z) t ω) 𝓕 Q := by
    subst hq'
    exact Markov92562e40.L0.core_U_super0 𝓕 P Q X hX hS r hr hψ hQ α hα 0 le_rfl _ rfl
      0 (-z) (by linarith)
  have heq : (fun (t : ℝ≥0) ω => U P X α 0 q 0 (-z) t ω) =
      (fun (t : ℝ≥0) ω => Real.exp (-α * (t : ℝ)) * uR P X q (Shared.refl 0 (-z) X t ω)) := by
    funext t ω
    unfold U
    rw [uR_eq P X q _ hp_pos, add_zero, zero_mul, add_zero]
  rw [← heq]
  exact hsup

lemma Z_ge_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (q x : ℝ) (hq : 0 ≤ q) : 1 ≤ Shared.Z P X 0 q x := by
  show 1 ≤ 1 + q * ∫ y in Set.Iic x, Shared.scaleFunExt (Shared.tilt P X 0) q y
  have : 0 ≤ ∫ y in Set.Iic x, Shared.scaleFunExt (Shared.tilt P X 0) q y := by
    apply setIntegral_nonneg measurableSet_Iic
    intro y _
    unfold Shared.scaleFunExt
    rw [if_pos hq]
    exact (Avram2004.H48e.scaleFun_props _ _).1 y
  nlinarith

theorem exp_bound {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hS : Shared.Standing P X) (r α q : ℝ) (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r)
    (hQ : Shared.IsEsscher 𝓕 P Q X r) (hα : 0 < α) (hq : q = α + r)
    (z : ℝ) (hz : 0 ≤ z) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-α * (t : ℝ) + Shared.refl 0 (-z) X t ω)
        * Shared.Z P X 0 q (kappaStar P X q - Shared.refl 0 (-z) X t ω)) ∂Q
      ≤ ENNReal.ofReal (Real.exp z * Shared.Z P X 0 q (kappaStar P X q - z)) := by
  have hp_pos : 0 < q := by linarith
  have hsup := value_super 𝓕 P Q X hX hS r α q hr hψ hQ hα hq z hz
  set M := fun (t : ℝ≥0) ω => Real.exp (-α * (t : ℝ)) * uR P X q (Shared.refl 0 (-z) X t ω) with hM
  have hpt : ∀ ω, Real.exp (-α * (t : ℝ) + Shared.refl 0 (-z) X t ω)
        * Shared.Z P X 0 q (kappaStar P X q - Shared.refl 0 (-z) X t ω) = M t ω := by
    intro ω
    simp only [hM, uR, Real.exp_add]
    ring
  have hnn : ∀ ω, 0 ≤ M t ω := by
    intro ω
    simp only [hM, uR]
    have := Z_ge_one P X q (kappaStar P X q - Shared.refl 0 (-z) X t ω) hp_pos.le
    positivity
  have h0 : ∀ ω, M 0 ω = uR P X q z := by
    intro ω
    simp only [hM, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul]
    rw [AsmCR.refl_at_zero z hz X ω (hX.isSNLevy.start_zero ω)]
  have hle : ∫ ω, M t ω ∂Q ≤ ∫ ω, M 0 ω ∂Q := by
    have := hsup.setIntegral_le (zero_le (a := t)) MeasurableSet.univ
    simpa only [Measure.restrict_univ] using this
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (hsup.integrable t) (Eventually.of_forall hnn)]
  apply ENNReal.ofReal_le_ofReal
  calc ∫ ω, M t ω ∂Q ≤ ∫ ω, M 0 ω ∂Q := hle
    _ = uR P X q z := by simp_rw [h0]; rw [integral_const]; simp
    _ = _ := rfl

end Avram2004.Russian.RU

open MeasureTheory ProbabilityTheory Filter Topology Avram2004 Avram2004.Russian in
theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hS : Shared.Standing P X) (r α q : ℝ) (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r)
    (hQ : Shared.IsEsscher 𝓕 P Q X r) (hα : 0 < α) (hq : q = α + r)
    (z : ℝ) (hz : 0 ≤ z) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-α * (t : ℝ) + Shared.refl 0 (-z) X t ω)
        * Shared.Z P X 0 q (kappaStar P X q - Shared.refl 0 (-z) X t ω)) ∂Q
      ≤ ENNReal.ofReal (Real.exp z * Shared.Z P X 0 q (kappaStar P X q - z)) :=
  Avram2004.Russian.RU.exp_bound 𝓕 P Q X hX hS r α q hr hψ hQ hα hq z hz t
