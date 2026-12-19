-- Prove2me | solution 1 for UniformKIV.asymptotic_quantile_comparisons_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:54:31.868586+00:00
-- url     : https://prove2.me/submissions/483c8d3e-1228-4d8f-b1a4-b5976ca62d11
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_92.hex_ac.Thm_UniformKIV_gaussian_coupling_asymptotic
import Theorems.hex_cf.hex_c3.Thm_UniformKIV_bootstrap_coupling_asymptotic
import Theorems.hex_51.hex_13.Thm_UniformKIV_gaussian_norm_lower_asymptotic
import Theorems.hex_94.hex_fa.Thm_UniformKIV_bias_negligible_asymptotic
import Theorems.hex_b4.hex_0d.Thm_UniformKIV_coupling_quantile_comparisons
import Theorems.hex_d8.hex_85.Thm_UniformKIV_hHat_measurable

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory Filter UniformKIV

lemma bootB_measurable_aux {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ lam : ℝ) :
    Measurable (fun hm : Fin n → Fin n → ℝ => bootB M n D μ lam hm) := by
  unfold bootB
  fun_prop

theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (hWS : ∀ f : Hx, ∃ u : Hz, condExp zSigma M.P (fun o => ⟪f, M.ψ o.2.1⟫_ℝ) =ᵐ[M.P]
      fun o => ⟪u, M.ϕ o.1⟫_ℝ)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4)
    (χ : ℝ) (hχ0 : 0 < χ) (hχ1 : χ < 1) :
    ∃ (a K : ℝ) (d qlo qhi : ℕ → ℝ), 0 < a ∧ 0 < K ∧
      ∀ᶠ n : ℕ in atTop,
        let P := sampleLaw M n
        let t := fun D => tHat M n D (μ n) (lam n) χ
        let e := fun D => Real.sqrt n * ‖M.h0 - hHat M n D (μ n) (lam n)‖
        0 < qlo n ∧ d n / qlo n ≤ K * (n : ℝ) ^ (-a) ∧
        (∃ E : Set (Fin n → 𝒵 × 𝒳 × ℝ), P.real Eᶜ ≤ 1/(n:ℝ) ∧
          ∀ x ∈ E, qlo n - d n ≤ t x ∧ t x ≤ qhi n + d n) ∧
        1 - χ - 2*(1/(n:ℝ)) ≤ P.real {x | e x ≤ qlo n + d n} ∧
        P.real {x | e x ≤ qhi n - d n} ≤ 1 - χ + 2*(1/(n:ℝ)) := by
  have hP := hM.1
  obtain ⟨a1, K1, ha1, hK1, hGC⟩ := gaussian_coupling_asymptotic M κx κz σbar σlow hM hNF α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime hA3 hD1 hbias hTable2 hTable3
  obtain ⟨a2, K2, ha2, hK2, hBC⟩ := bootstrap_coupling_asymptotic M κx κz σbar σlow hM hNF α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime hA3 hD1 hbias hTable2 hTable3
  obtain ⟨c, hc, hVL⟩ := gaussian_norm_lower_asymptotic M κx κz σbar σlow hM hNF α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime hA3 hD1 hbias hTable2 hTable3
  obtain ⟨a3, K3, ha3, hK3, hBN⟩ := bias_negligible_asymptotic M κx κz σbar σlow hM hNF α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime hA3 hD1 hbias hTable2 hTable3
  obtain ⟨cm, hcm⟩ := hA3
  obtain ⟨c1, c2, hD⟩ := hD1
  set S : ℕ → ℝ := fun n => Real.sqrt (mtilde M (μ n) (lam n)) with hS
  have hSpos : ∀ n, 0 < S n := by
    intro n
    have h1 := hcm n
    have hl := (hD n).2.2.1
    exact Real.sqrt_pos.2 (lt_of_lt_of_le (mul_pos h1.1 (Real.rpow_pos_of_pos hl _)) h1.2)
  set a := min (min a1 a2) (min a3 1) with ha_def
  have ha : 0 < a := lt_min (lt_min ha1 ha2) (lt_min ha3 one_pos)
  set Qn : ℕ → ℝ := fun n => K1 * (n : ℝ) ^ (-a1) * S n
  set Rn : ℕ → ℝ := fun n => K2 * (n : ℝ) ^ (-a2) * S n
  set Bn : ℕ → ℝ := fun n => K3 * (n : ℝ) ^ (-a3) * S n
  set Ln : ℕ → ℝ := fun n => c * S n
  set dn : ℕ → ℝ := fun n => Qn n + Rn n + Bn n + Ln n / n
  have hVL' := hVL ((1 - χ) / 2) (by linarith)
  have hn1 : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) < χ ∧ 1 / (n : ℝ) < (1 - χ) / 2 ∧ 1 ≤ n := by
    have h1 := (tendsto_one_div_atTop_nhds_zero_nat).eventually (gt_mem_nhds hχ0)
    have h2 := (tendsto_one_div_atTop_nhds_zero_nat).eventually
      (gt_mem_nhds (show (0:ℝ) < (1 - χ) / 2 by linarith))
    filter_upwards [h1, h2, eventually_ge_atTop 1] with n a b c using ⟨a, b, c⟩
  have hkey : ∀ᶠ n : ℕ in atTop, ∃ q : ℝ × ℝ, Ln n ≤ q.1 ∧
      (∃ E : Set (Fin n → 𝒵 × 𝒳 × ℝ), (sampleLaw M n).real Eᶜ ≤ 1 / (n : ℝ) ∧ ∀ x ∈ E,
        q.1 - dn n ≤ tHat M n x (μ n) (lam n) χ ∧ tHat M n x (μ n) (lam n) χ ≤ q.2 + dn n) ∧
      1 - χ - 2 * (1 / (n : ℝ)) ≤ (sampleLaw M n).real
        {x | Real.sqrt n * ‖M.h0 - hHat M n x (μ n) (lam n)‖ ≤ q.1 + dn n} ∧
      (sampleLaw M n).real {x | Real.sqrt n * ‖M.h0 - hHat M n x (μ n) (lam n)‖ ≤ q.2 - dn n}
        ≤ 1 - χ + 2 * (1 / (n : ℝ)) := by
    filter_upwards [hGC, hBC, hVL', hBN, hn1] with n hgc hbc hvl hbn hn
    obtain ⟨ν, π, hν, hπ, hπ1, hπ2, hgc'⟩ := hgc
    obtain ⟨κ, hκm, hκ1, hκ2, hbc'⟩ := hbc ν hν
    haveI := hν.1
    haveI : IsProbabilityMeasure (sampleLaw M n) := by unfold sampleLaw; infer_instance
    haveI : IsProbabilityMeasure (multLaw n) := by unfold multLaw; infer_instance
    have hμn := (hD n).1
    have hln := (hD n).2.2.1
    set G : (Fin n → 𝒵 × 𝒳 × ℝ) → Hx :=
      fun D => Real.sqrt n • (hHat M n D (μ n) (lam n) - hml M (μ n) (lam n)) with hGdef
    have hG : Measurable G :=
      ((hHat_measurable M hM.2.1 hM.2.2.1 n _ _ hμn hln).sub_const _).const_smul _
    set b : Hx := Real.sqrt n • (hml M (μ n) (lam n) - M.h0) with hbdef
    have hb : ‖b‖ ≤ Bn n := by
      rw [hbdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hbn
    have hSn := hSpos n
    have hLn : 0 < Ln n := mul_pos hc hSn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn.2.2
    have hvl2 : (ν {z | ‖z‖ < Ln n}).toReal < 1 - χ - 1 / n := by
      have hm : MeasurableSet {z : Hx | c * S n ≤ ‖z‖} := measurableSet_le measurable_const measurable_norm
      have hc' : {z : Hx | ‖z‖ < Ln n} = {z : Hx | c * S n ≤ ‖z‖}ᶜ := by
        ext z; simp [Ln, not_le]
      rw [hc', prob_compl_eq_one_sub hm, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
      simp only [ENNReal.toReal_one]
      have h3 := hvl ν hν
      have := hn.2.1
      linarith
    obtain ⟨ql, qh, hql, ⟨E, hE, hEt⟩, hlo, hhi⟩ := coupling_quantile_comparisons
      (sampleLaw M n) (multLaw n) ν G hG b (fun D hm => bootB M n D (μ n) (lam n) hm)
      (fun D => bootB_measurable_aux M n D _ _) π hπ1 hπ2 (fun D => κ D) (fun D => inferInstance)
      hκ1 hκ2 χ (1 / n) (Qn n) (Rn n) (Bn n) (Ln n) (Ln n / n) hχ1 (by positivity) hn.1
      (by positivity) (by positivity) (by positivity) hLn hgc' hbc' hb hvl2
    have heq : ∀ x, Real.sqrt n * ‖M.h0 - hHat M n x (μ n) (lam n)‖ = ‖G x + b‖ := by
      intro x
      rw [hGdef, hbdef, ← smul_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        norm_sub_rev]
      congr 2; abel
    refine ⟨(ql, qh), hql, ⟨E, hE, fun x hx => hEt x hx⟩, ?_, ?_⟩
    · simp only [heq]; exact hlo
    · simp only [heq]; exact hhi
  obtain ⟨N, hN⟩ := eventually_atTop.1 hkey
  have hch : ∀ n : ℕ, ∃ q : ℝ × ℝ, N ≤ n → (Ln n ≤ q.1 ∧
      (∃ E : Set (Fin n → 𝒵 × 𝒳 × ℝ), (sampleLaw M n).real Eᶜ ≤ 1 / (n : ℝ) ∧ ∀ x ∈ E,
        q.1 - dn n ≤ tHat M n x (μ n) (lam n) χ ∧ tHat M n x (μ n) (lam n) χ ≤ q.2 + dn n) ∧
      1 - χ - 2 * (1 / (n : ℝ)) ≤ (sampleLaw M n).real
        {x | Real.sqrt n * ‖M.h0 - hHat M n x (μ n) (lam n)‖ ≤ q.1 + dn n} ∧
      (sampleLaw M n).real {x | Real.sqrt n * ‖M.h0 - hHat M n x (μ n) (lam n)‖ ≤ q.2 - dn n}
        ≤ 1 - χ + 2 * (1 / (n : ℝ))) := by
    intro n
    by_cases h : N ≤ n
    · obtain ⟨q, hq⟩ := hN n h
      exact ⟨q, fun _ => hq⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose f hf using hch
  refine ⟨a, (K1 + K2 + K3) / c + 1, dn, fun n => (f n).1, fun n => (f n).2, ha, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hnN hn1
  obtain ⟨h1, h2, h3, h4⟩ := hf n hnN
  have hSn := hSpos n
  have hLn : 0 < Ln n := mul_pos hc hSn
  have hq : 0 < (f n).1 := lt_of_lt_of_le hLn h1
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  refine ⟨hq, ?_, h2, h3, h4⟩
  have hd0 : 0 ≤ dn n := by
    simp only [dn, Qn, Rn, Bn, Ln]; positivity
  have hpa : ∀ ai : ℝ, a ≤ ai → (n : ℝ) ^ (-ai) ≤ (n : ℝ) ^ (-a) := fun ai h =>
    Real.rpow_le_rpow_of_exponent_le hnr (by linarith)
  have p1 := hpa a1 (le_trans (min_le_left _ _) (min_le_left _ _))
  have p2 := hpa a2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have p3 := hpa a3 (le_trans (min_le_right _ _) (min_le_left _ _))
  have p4 : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-a) := by
    have := hpa 1 (le_trans (min_le_right _ _) (min_le_right _ _))
    rwa [Real.rpow_neg_one, ← one_div] at this
  calc dn n / (f n).1 ≤ dn n / Ln n := div_le_div_of_nonneg_left hd0 hLn h1
    _ = (K1 * (n : ℝ) ^ (-a1) + K2 * (n : ℝ) ^ (-a2) + K3 * (n : ℝ) ^ (-a3)) / c + 1 / n := by
        simp only [dn, Qn, Rn, Bn, Ln]; field_simp
    _ ≤ (K1 * (n : ℝ) ^ (-a) + K2 * (n : ℝ) ^ (-a) + K3 * (n : ℝ) ^ (-a)) / c + (n : ℝ) ^ (-a) := by
        gcongr
    _ = ((K1 + K2 + K3) / c + 1) * (n : ℝ) ^ (-a) := by field_simp
