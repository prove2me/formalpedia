-- Prove2me | solution 1 for MFHeisGibbs.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T07:11:33.724351+00:00
-- url     : https://prove2.me/submissions/e843aa89-c83d-4841-9897-a3163006c91a

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Mathlib
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing
import Theorems.hex_18.hex_e2.Thm_MFHeisGibbs_zero_temperature_ground_dimension
import Theorems.hex_24.hex_5a.Thm_MFHeisGibbs_zero_temperature_unique_stationary_state
import Theorems.hex_4a.hex_8d.Thm_MFHeisGibbs_zero_temperature_magnetization_bounds
import Theorems.hex_26.hex_55.Thm_MFHeisGibbs_zero_temperature_relaxation_estimates
open MFHeisGibbs
noncomputable section
set_option maxHeartbeats 2400000
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
open Real Matrix MFHeisGibbs MeasureTheory ProbabilityTheory
namespace PhaseTheoremThreeProof
theorem gaussian_kernel_overlap (f : ℝ → ℂ) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (ν μ : ℝ) :
    oftKernel β s f ν μ =
      Real.exp (-(β * (ν - μ)) ^ 2 / (8 * s ^ 2)) *
        ∫ u : ℝ, ‖f (u + β * ((ν + μ)/2))‖ ^ 2 ∂(gaussianReal (s^2/2) (s^2).toNNReal) := by
  let m := (ν + μ)/2
  let c := s^2/2 - β*m
  let E := Real.exp (-(β * (ν - μ)) ^ 2 / (8 * s ^ 2))
  let G := fun u : ℝ => gaussianPDFReal (s^2/2) (s^2).toNNReal u * ‖f (u + β*m)‖^2
  have hv : (s^2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hs)).ne'
  have hco : ((s^2).toNNReal : ℝ) = s^2 := by simp [sq_nonneg]
  have hsqrt : Real.sqrt (2 * Real.pi * s^2) = Real.sqrt (2 * Real.pi) * s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have product (ω : ℝ) : gHat β s (ω-ν) * gHat β s (ω-μ) =
      β * E * gaussianPDFReal (s^2/2) (s^2).toNNReal (β*ω+c) := by
    simp only [gHat, gaussianPDFReal, hco, hsqrt]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity), ← Real.exp_add]
    dsimp only [E, c, m]
    have hpow : - (β^2 * (ω-ν)^2) / (4*s^2) + - (β^2 * (ω-μ)^2) / (4*s^2) =
        - (β*(ν-μ))^2 / (8*s^2) + - (β*ω+(s^2/2 - β*((ν+μ)/2))-s^2/2)^2 / (2*s^2) := by
      field_simp
      ring
    rw [hpow, Real.exp_add]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hshift : (∫ ω : ℝ, G (β*ω+c)) = β⁻¹ * ∫ u, G u := by
    change (∫ ω : ℝ, (fun y => G (y+c)) (β*ω)) = _
    have eq := Measure.integral_comp_mul_left (fun y => G (y+c)) β
    simpa only [integral_add_right_eq_self G c, abs_of_pos (inv_pos.mpr hβ), smul_eq_mul] using eq
  rw [integral_gaussianReal_eq_integral_smul hv]
  change oftKernel β s f ν μ = E * ∫ u, G u
  calc
    _ = ∫ ω : ℝ, (β*E) * G (β*ω+c) := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [mul_assoc, product]
      simp only [G, show β*ω+c+β*m=β*ω+s^2/2 by dsimp [c]; ring]
      ring
    _ = _ := by rw [integral_const_mul, hshift]; field_simp
end PhaseTheoremThreeProof
end
section
open Set
namespace PhaseTheoremThreeProof
theorem rate_comparison {f : ℝ → ℂ} (hf : IsKMSFilter f) (x : ℝ) :
    cStar f * ‖fM x‖ ^ 2 ≤ ‖f x‖ ^ 2 ∧ ‖f x‖ ^ 2 ≤ ‖fM x‖ ^ 2 := by
  have negHalf (y : ℝ) (hy : y ≤ 0) : cStar f ≤ ‖f y‖ ^ 2 ∧ ‖f y‖ ^ 2 ≤ 1 := by
    refine ⟨csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; positivity⟩ ⟨y, hy, rfl⟩, ?_⟩
    nlinarith [hf.2.1 y, norm_nonneg (f y), sq_nonneg (1 - ‖f y‖),
      mul_nonneg (sub_nonneg.mpr (hf.2.1 y)) (add_nonneg (show (0:ℝ) ≤ 1 by norm_num) (norm_nonneg (f y)))]
  by_cases hx : x ≤ 0
  · simpa [fM, hx] using negHalf x hx
  · have h := negHalf (-x) (by linarith)
    have he : ‖f x‖ = Real.exp (-x / 2) * ‖f (-x)‖ := by
      conv_lhs => rw [hf.1.2 x]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_conj]
    rw [he, mul_pow]
    simp only [fM, if_neg hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    constructor
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left h.1 (sq_nonneg (Real.exp (-x/2)))
    · simpa using mul_le_mul_of_nonneg_left h.2 (sq_nonneg (Real.exp (-x/2)))
end PhaseTheoremThreeProof
end
section
open MeasureTheory ProbabilityTheory MFHeisGibbs
namespace PhaseTheoremThreeProof
theorem oft_diagonal_pos {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : IsKMSFilter f) (u : ℝ) : 0 < oftKernel β s f u u := by
  let μ := gaussianReal (s^2/2) (s^2).toNNReal
  let g (x : ℝ) := ‖f (x+β*((u+u)/2))‖^2
  have positive (x : ℝ) : 0 < g x := by
    let y := x+β*((u+u)/2)
    have hM : 0 < ‖fM y‖^2 := by unfold fM; split_ifs <;> simp [Real.exp_ne_zero]
    exact (mul_pos hf.2.2 hM).trans_le (rate_comparison hf y).1
  have hint : Integrable g μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono'
    · exact ((hf.1.1.comp (continuous_id.add continuous_const)).norm.pow 2).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_pos (positive x)]
      simpa [g] using pow_le_pow_left₀ (norm_nonneg _) (hf.2.1 (x+β*((u+u)/2))) 2
  rw [gaussian_kernel_overlap f hβ hs]
  simp only [sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, one_mul]
  apply (integral_pos_iff_support_of_nonneg (fun x => (positive x).le) hint).2
  have hsupp : Function.support g = Set.univ := Set.eq_univ_of_forall fun x => (positive x).ne'
  simp [hsupp, μ]
theorem bSigma_pos {s : ℝ} (hs : 0 < s) {f : ℝ → ℂ} (hf : IsKMSFilter f) :
    0 < bSigma s f := by
  have h := oft_diagonal_pos (β:=1) (by norm_num) hs hf 0
  rw [gaussian_kernel_overlap _ (by norm_num) hs] at h
  simpa [bSigma] using h
end PhaseTheoremThreeProof
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
open MFHeisGibbs
namespace PhaseTheoremThreeProof
theorem time_lower_of_exponential_mode {ε r t : ℝ} (hr : 0 < r) (he : 0 < ε)
    (he4 : ε ≤ 1/4) (h : Real.exp (-(r*t))/2 ≤ ε) :
    Real.log (1/ε)/(2*r) ≤ t := by
  have h4 : 4 ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
  have half : Real.log 2 ≤ Real.log (1/ε)/2 := by
    have hlog := Real.log_le_log (by norm_num : 0 < (2:ℝ)*2)
      (show (2:ℝ)*2 ≤ 1/ε by norm_num; simpa only [one_div] using h4)
    rw [Real.log_mul (by norm_num) (by norm_num)] at hlog
    linarith
  have hx : -(r*t) ≤ Real.log (2*ε) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (by positivity)]
    linarith
  rw [Real.log_mul (by norm_num) he.ne'] at hx
  rw [one_div, Real.log_inv] at half ⊢
  apply (div_le_iff₀ (by positivity)).mpr
  linarith
end PhaseTheoremThreeProof
end
section
end
section
end
section
open Matrix MFHeisGibbs
namespace PhaseTheoremThreeProof
theorem mixing_time_from_cold_tail {n : ℕ} (hn : 0 < n) (L : Module.End ℂ (Op n))
    {κ a : ℝ} (hk : 0 < κ)
    (upper : ∀ t : ℝ, 0 ≤ t → dL L t ≤ 6 * Real.exp (-(κ/(n:ℝ)*t)))
    (lower : ∀ (t ε : ℝ), 0 < ε → ε ≤ 1/4 → dL L t ≤ ε →
      (n:ℝ)*Real.log (1/ε)/(8*a) ≤ t) {ε : ℝ} (he : 0 < ε) (he4 : ε ≤ 1/4) :
    (1/(8*a))*((n:ℝ)*Real.log (1/ε)) ≤ tmix L ε ∧
    tmix L ε ≤ (3/κ)*((n:ℝ)*Real.log (1/ε)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h4 : 4 ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
  have logpos := Real.log_nonneg (show 1 ≤ 1/ε by linarith)
  let T := (3/κ)*((n:ℝ)*Real.log (1/ε))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have ht : κ/(n:ℝ)*T = (3:ℕ)*Real.log (1/ε) := by dsimp [T]; field_simp
  have hexp : Real.exp (-(κ/(n:ℝ)*T)) = ε^3 := by
    rw [ht, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (one_div_pos.mpr he)]
    simp [one_div]
  have witness : T ∈ {t : ℝ | 0 ≤ t ∧ dL L t ≤ ε} := by
    refine ⟨hT,(upper T hT).trans ?_⟩
    rw [hexp]
    have hsq := mul_self_le_mul_self he.le he4
    nlinarith only [mul_le_mul_of_nonneg_right hsq he.le, he.le]
  refine ⟨le_csInf ⟨T,witness⟩ ?_, csInf_le ⟨0,fun _ h => h.1⟩ witness⟩
  rintro t ⟨_,hd⟩
  calc
    _ = (n:ℝ) * Real.log (1/ε) / (8*a) := by ring
    _ ≤ t := lower t ε he he4 hd
theorem zeroTempBounds_from_rates {n : ℕ} (hn : 0 < n) (L : Module.End ℂ (Op n))
    {κ a : ℝ} (hk : 0 < κ)
    (state : IsState (rhoInf n)) (unique : ∀ η : Op n, IsState η → (hsAdjoint L η = 0 ↔ η = rhoInf n))
    (gapLow : κ/(n:ℝ) ≤ specGap L) (gapHigh : specGap L ≤ 4*a/(n:ℝ))
    (upper : ∀ t : ℝ, 0 ≤ t → dL L t ≤ 6 * Real.exp (-(κ/(n:ℝ)*t)))
    (lower : ∀ (t ε : ℝ), 0 < ε → ε ≤ 1/4 → dL L t ≤ ε → (n:ℝ)*Real.log (1/ε)/(8*a) ≤ t) :
    ZeroTempBounds (min κ (1/(8*a))) (max (4*a) (3/κ)) L := by
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  refine ⟨unique,state,(div_le_div_of_nonneg_right (min_le_left ..) hn').trans gapLow,
    gapHigh.trans (div_le_div_of_nonneg_right (le_max_left ..) hn'),?_⟩
  intro ε he he4
  obtain ⟨lo,hi⟩ := mixing_time_from_cold_tail hn L hk upper lower he he4
  have h4 : 4 ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
  have hlog : 0 ≤ (n:ℝ)*Real.log (1/ε) := mul_nonneg hn' (Real.log_nonneg (by linarith))
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_right ..) hlog).trans lo,
    hi.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hlog)⟩
end PhaseTheoremThreeProof
end
section
open Matrix Filter Topology MFHeisGibbs
namespace PhaseTheoremThreeProof.PublicAssembly
private theorem from_estimates (n : ℕ+) (L : Module.End ℂ (Op n)) {a κ : ℝ}
    (ha : 0 < a) (hk : 0 < κ) (state : IsState (rhoInf n))
    (unique : ∀ η : Op n, IsState η → (hsAdjoint L η = 0 ↔ η = rhoInf n))
    (gapHigh : specGap L ≤ 4*a/(n:ℝ))
    (mode : ∀ t : ℝ, Real.exp (-(4*a/(n:ℝ)*t))/2 ≤ dL L t)
    (relax : κ/(n:ℝ) ≤ specGap L ∧ ∀ t : ℝ, 0 ≤ t → dL L t ≤ 6*Real.exp (-(κ/(n:ℝ)*t))) :
    ZeroTempBounds (min κ (1/(8*a))) (max (4*a) (3/κ)) L := by
  apply zeroTempBounds_from_rates n.pos L hk state unique relax.1 gapHigh relax.2
  intro t ε he he4 ht
  have rhs := time_lower_of_exponential_mode (r:=4*a/(n:ℝ)) (by positivity) he he4 ((mode t).trans ht)
  convert rhs using 1 <;> field_simp <;> ring
theorem theorem_three_reduced :
    (∀ n : ℕ, 2 ≤ n → trace (groundProj n) = (n : ℂ) + 1) ∧
    (∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 → ∃ c > 0, ∃ C > 0, ∀ cm : ℝ, c₀ ≤ cm → cm ≤ 1 → ∀ n : ℕ, 2 ≤ n →
      ZeroTempBounds c C (LCinf c₀ cm n) ∧ ZeroTempBounds c C (LDinf c₀ cm n)) ∧
    (∀ (f : ℝ → ℂ) (c₀ cm : ℝ), IsKMSFilter f → f 0 = c₀ → Tendsto f atBot (𝓝 (cm : ℂ)) →
      0 < c₀ → c₀ ≤ cm → cm ≤ 1 → ∀ s : ℝ, 0 < s → ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
        ZeroTempBounds c C (LFinf cm (bSigma s f) n)) := by
  obtain ⟨state,uniqueCD,uniqueF⟩ := zero_temperature_unique_stationary_state
  refine ⟨zero_temperature_ground_dimension,?_,?_⟩
  · intro c₀ hc hc1
    let a := c₀^2
    have ha : 0 < a := sq_pos_of_pos hc
    refine ⟨min a (1/(8*a)), lt_min ha (by positivity), max (4*a) (3/a), lt_max_of_lt_left (by positivity), ?_⟩
    intro cm hm hm1 n hn
    let p : ℕ+ := ⟨n,by omega⟩
    have hm₂ : a ≤ cm^2 := pow_le_pow_left₀ hc.le hm 2
    obtain ⟨hi,lo⟩ := zero_temperature_magnetization_bounds p c₀ cm a hc ha
    have relax := zero_temperature_relaxation_estimates p hn c₀ cm a a hc hm ha ha le_rfl hm₂ le_rfl
    have u := uniqueCD c₀ hc hc1 cm hm hm1 n hn
    exact ⟨from_estimates p _ ha ha (state n hn) (fun η hη => (u η hη).1) hi.1 (fun t => (lo t).1)
        (relax _ (Or.inl rfl)),
      from_estimates p _ ha ha (state n hn) (fun η hη => (u η hη).2) hi.2.1 (fun t => (lo t).2.1)
        (relax _ (Or.inr (Or.inl rfl)))⟩
  · intro f c₀ cm hf h0 hlim hc hm hm1 s hs
    let a := bSigma s f
    let κ := min (c₀^2) a
    have ha : 0 < a := bSigma_pos hs hf
    have hk : 0 < κ := lt_min (sq_pos_of_pos hc) ha
    refine ⟨min κ (1/(8*a)), lt_min hk (by positivity), max (4*a) (3/κ), lt_max_of_lt_left (by positivity), ?_⟩
    intro n hn
    let p : ℕ+ := ⟨n,by omega⟩
    have hm₂ : c₀^2 ≤ cm^2 := pow_le_pow_left₀ hc.le hm 2
    obtain ⟨hi,lo⟩ := zero_temperature_magnetization_bounds p c₀ cm a hc ha
    have relax := zero_temperature_relaxation_estimates p hn c₀ cm a κ hc hm ha hk (min_le_left ..)
      ((min_le_left ..).trans hm₂) (min_le_right ..)
    exact from_estimates p _ ha hk (state n hn) (uniqueF f c₀ cm hf h0 hlim hc hm hm1 s hs n hn)
      hi.2.2 (fun t => (lo t).2.2) (relax _ (Or.inr (Or.inr rfl)))
end PhaseTheoremThreeProof.PublicAssembly
end
open Filter Topology Matrix MFHeisGibbs
theorem solution :
    (∀ n : ℕ, 2 ≤ n → trace (groundProj n) = (n : ℂ) + 1) ∧
    (∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 → ∃ c > 0, ∃ C > 0, ∀ cm : ℝ, c₀ ≤ cm → cm ≤ 1 → ∀ n : ℕ, 2 ≤ n →
      ZeroTempBounds c C (LCinf c₀ cm n) ∧ ZeroTempBounds c C (LDinf c₀ cm n)) ∧
    (∀ (f : ℝ → ℂ) (c₀ cm : ℝ), IsKMSFilter f → f 0 = c₀ → Tendsto f atBot (𝓝 (cm : ℂ)) →
      0 < c₀ → c₀ ≤ cm → cm ≤ 1 → ∀ s : ℝ, 0 < s → ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
        ZeroTempBounds c C (LFinf cm (bSigma s f) n)) := PhaseTheoremThreeProof.PublicAssembly.theorem_three_reduced
