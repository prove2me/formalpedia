-- Prove2me | solution 1 for GenEmpLik.Coverage.Supplement.theorem_8_corrected
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:14:36.645255+00:00
-- url     : https://prove2.me/submissions/dc4eb38b-3473-4e0e-b75e-5d976f905d6a

import Mathlib
import Definitions.hex_ac.hex_70.Def_GenEmpLik_Coverage_AssumptionA
import Definitions.hex_f8.hex_8a.Def_GenEmpLik_Coverage_optimalValue
import Definitions.hex_f9.hex_16.Def_GenEmpLik_Coverage_Supplement_AssumptionC
import Definitions.hex_17.hex_a8.Def_GenEmpLik_Coverage_Supplement_AssumptionD
import Definitions.hex_17.hex_83.Def_GenEmpLik_Coverage_Supplement_robustProblem
import Definitions.hex_cb.hex_e9.Def_VarianceRegularization_Expansion_empMean

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

open GenEmpLik
open GenEmpLik.Coverage
open GenEmpLik.Coverage.Supplement

/-- Theorem 8, p. 17, with the loss strong law used on p. 48 made explicit for
its dependent-data extension. Both laws hold for every iid sample by the SLLN.
No common envelope or bounded decision domain is assumed. Extended-real value
convergence does not silently replace an unbounded early infimum by zero. -/
theorem solution
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → Ξ) (d : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (f : ℝ → EReal) (ρ ε : ℝ) (hρ : 0 ≤ ρ) (hε : 0 < ε)
    (hA : GenEmpLik.Coverage.AssumptionA f)
    (hX : X.Nonempty) (hclosed : IsClosed X)
    (hC : AssumptionC X ℓ (μ.map (ξ 0)))
    (hD : AssumptionD X ℓ (μ.map (ξ 0)))
    (hℓmeas : ∀ x ∈ X, Measurable (ℓ x))
    (hmoment : ∀ x ∈ X,
      Integrable (fun z => |ℓ x z| ^ (1 + ε)) (μ.map (ξ 0)))
    (g : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (hglower : ∀ x ∈ X, ∃ U ∈ 𝓝 x,
      ∀ z, ∀ y ∈ U ∩ X, g x z ≤ ℓ y z)
    (hgint : ∀ x ∈ X, Integrable (g x) (μ.map (ξ 0)))
    (hξmeas : ∀ i, Measurable (ξ i))
    (hξident : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hlosslaw : ∀ x ∈ X, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => VarianceRegularization.Expansion.empMean
        (fun i : Fin n => ℓ x (ξ i ω))) atTop (𝓝 (∫ z, ℓ x z ∂(μ.map (ξ 0)))))
    (hmomentlaw : ∀ x ∈ X, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => VarianceRegularization.Expansion.empMean
        (fun i : Fin n => |ℓ x (ξ i ω)| ^ (1 + ε))) atTop
        (𝓝 (∫ z, |ℓ x z| ^ (1 + ε) ∂(μ.map (ξ 0))))) :
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => μ {ω |
      robustValue X ℓ f ρ (fun i : Fin n => ξ i ω) <
        ((GenEmpLik.Coverage.optimalValue X ℓ (μ.map (ξ 0)) - δ : ℝ) : EReal) ∨
      ((GenEmpLik.Coverage.optimalValue X ℓ (μ.map (ξ 0)) + δ : ℝ) : EReal) <
        robustValue X ℓ f ρ (fun i : Fin n => ξ i ω)}) atTop (𝓝 0)) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => μ {ω |
      ENNReal.ofReal δ < GenEmpLik.Consistency.inclDist
        (robustSolutions X ℓ f ρ (fun i : Fin n => ξ i ω))
        (GenEmpLik.Consistency.argminSet X
          (fun x => ∫ z, ℓ x z ∂(μ.map (ξ 0))))}) atTop (𝓝 0)) := by
            classical
            let P := μ.map (ξ 0)
            have hP : IsProbabilityMeasure P := by
              dsimp [P]
              exact Measure.isProbabilityMeasure_map (hξmeas 0).aemeasurable
            have hint : ∀ x ∈ X, Integrable (ℓ x) P := by
              intro x hx
              have h := integrable_norm_rpow_of_le
                (hℓmeas x hx).aestronglyMeasurable (p := 1) (q := 1 + ε)
                (by norm_num) (by linarith) (by linarith)
                (by simpa only [Real.norm_eq_abs] using hmoment x hx)
              exact (integrable_norm_iff (hℓmeas x hx).aestronglyMeasurable).mp (by simpa only [Real.rpow_one] using h)
            have hFconv : ConvexOn ℝ X (fun x => ∫ z, ℓ x z ∂P) := by
              clear * - hD hint
              refine ⟨hD.1, ?_⟩
              intro x hx y hy a b ha hb hab
              have hxy := hD.1 hx hy ha hb hab
              calc
                (∫ z, ℓ (a • x + b • y) z ∂P) ≤
                    ∫ z, a * ℓ x z + b * ℓ y z ∂P := by
                  apply integral_mono_ae (hint _ hxy) ((hint x hx).const_mul a |>.add ((hint y hy).const_mul b))
                  filter_upwards [hD.2] with z hz
                  exact hz.2.2.2 hx hy ha hb hab
                _ = a * (∫ z, ℓ x z ∂P) + b * (∫ z, ℓ y z ∂P) := by
                  rw [integral_add ((hint x hx).const_mul a) ((hint y hy).const_mul b),
                    integral_const_mul, integral_const_mul]
            have hlscloss : ∀ᵐ z ∂P, LowerSemicontinuousOn (fun x => ℓ x z) X := by
              filter_upwards [hC.1] with z hz
              intro x hx a ha
              have ht : (a : EReal) < extendedLoss X ℓ z x := by
                simpa only [extendedLoss, if_pos hx, EReal.coe_lt_coe_iff] using ha
              filter_upwards [(hz.2 x (a : EReal) ht).filter_mono nhdsWithin_le_nhds,
                self_mem_nhdsWithin] with y hy hyX
              simpa only [extendedLoss, if_pos hyX, EReal.coe_lt_coe_iff] using hy
            have hFclosed : ∀ a : ℝ,
                IsClosed {x | x ∈ X ∧ (∫ z, ℓ x z ∂P) ≤ a} := by
              intro a
              apply IsSeqClosed.isClosed
              intro u x hu hux
              have hx : x ∈ X := hclosed.mem_of_tendsto hux (Filter.Eventually.of_forall (fun n => (hu n).1))
              refine ⟨hx, ?_⟩
              obtain ⟨U, hU, hgU⟩ := hglower x hx
              have huU : ∀ᶠ n in atTop, u n ∈ U := hux hU
              have hlim : ∀ᵐ z ∂P, Tendsto (fun n => min (ℓ (u n) z) (ℓ x z)) atTop (𝓝 (ℓ x z)) := by
                filter_upwards [hlscloss] with z hz
                apply tendsto_order.mpr
                constructor
                · intro b hb
                  have he := (hz x hx b hb).filter_mono
                    (tendsto_nhdsWithin_iff.mpr ⟨hux, Filter.Eventually.of_forall (fun n => (hu n).1)⟩)
                  filter_upwards [he] with n hn
                  exact lt_min hn hb
                · intro b hb
                  exact Filter.Eventually.of_forall (fun n => lt_of_le_of_lt (min_le_right _ _) hb)
              have hbound : ∀ᶠ n in atTop, ∀ᵐ z ∂P,
                  ‖min (ℓ (u n) z) (ℓ x z)‖ ≤ |g x z| + |ℓ x z| := by
                filter_upwards [huU] with n hn
                exact Filter.Eventually.of_forall fun z => by
                  rw [Real.norm_eq_abs, abs_le]
                  have hg := hgU z (u n) ⟨hn, (hu n).1⟩
                  constructor
                  · apply le_min
                    · linarith [neg_abs_le (g x z), abs_nonneg (ℓ x z)]
                    · linarith [neg_abs_le (ℓ x z), abs_nonneg (g x z)]
                  · exact (min_le_right _ _).trans (by linarith [le_abs_self (ℓ x z), abs_nonneg (g x z)])
              have ht := tendsto_integral_filter_of_dominated_convergence
                (fun z => |g x z| + |ℓ x z|)
                (Filter.Eventually.of_forall (fun n => ((hℓmeas (u n) (hu n).1).min (hℓmeas x hx)).aestronglyMeasurable))
                hbound ((hgint x hx).abs.add (hint x hx).abs) hlim
              have hle : ∀ᶠ n in atTop, (∫ z, min (ℓ (u n) z) (ℓ x z) ∂P) ≤ a := by
                filter_upwards [huU] with n hn
                have hm : Integrable (fun z => min (ℓ (u n) z) (ℓ x z)) P := by
                  apply ((hgint x hx).abs.add (hint x hx).abs).mono'
                    ((hℓmeas (u n) (hu n).1).min (hℓmeas x hx)).aestronglyMeasurable
                  exact Filter.Eventually.of_forall fun z => by
                    change |min (ℓ (u n) z) (ℓ x z)| ≤ |g x z| + |ℓ x z|
                    rw [abs_le]
                    have hg := hgU z (u n) ⟨hn, (hu n).1⟩
                    constructor
                    · apply le_min
                      · linarith [neg_abs_le (g x z), abs_nonneg (ℓ x z)]
                      · linarith [neg_abs_le (ℓ x z), abs_nonneg (g x z)]
                    · exact (min_le_right _ _).trans (by linarith [le_abs_self (ℓ x z), abs_nonneg (g x z)])
                exact (integral_mono_ae hm (hint (u n) (hu n).1)
                  (Filter.Eventually.of_forall fun z => min_le_left _ _)).trans (hu n).2
              exact le_of_tendsto ht hle
            have hFlsc : LowerSemicontinuousOn (fun x => ∫ z, ℓ x z ∂P) X := by
              apply lowerSemicontinuousOn_iff_preimage_Iic.mpr
              intro a
              exact ⟨_, hFclosed a, by ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]; tauto⟩
            have hFmin : ∃ x ∈ X, ∀ y ∈ X, (∫ z, ℓ x z ∂P) ≤ ∫ z, ℓ y z ∂P := by
              clear * - hFlsc hX hC hclosed
              rcases hC.2 with hcompact | hcoercive
              · exact hFlsc.exists_isMinOn hX hcompact
              · obtain ⟨x₀, hx₀⟩ := hX
                obtain ⟨R, hR⟩ := hcoercive ((∫ z, ℓ x₀ z ∂P) + 1)
                let R' := max R ‖x₀‖
                let K := X ∩ Metric.closedBall 0 R'
                have hK : IsCompact K := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R').inter_left hclosed
                have hx₀K : x₀ ∈ K := ⟨hx₀, by simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_right R ‖x₀‖⟩
                obtain ⟨x, hxK, hxmin⟩ := (hFlsc.mono Set.inter_subset_left).exists_isMinOn ⟨x₀, hx₀K⟩ hK
                refine ⟨x, hxK.1, ?_⟩
                intro y hy
                by_cases hyK : y ∈ K
                · exact hxmin hyK
                · have hyR : R ≤ ‖y‖ := by
                    have hnot : ¬ ‖y‖ ≤ R' := by
                      intro h
                      exact hyK ⟨hy, by simpa only [Metric.mem_closedBall, dist_zero_right] using h⟩
                    exact (le_max_left _ _).trans (le_of_lt (lt_of_not_ge hnot))
                  exact (hxmin hx₀K).trans ((by linarith : (∫ z, ℓ x₀ z ∂P) ≤ (∫ z, ℓ x₀ z ∂P) + 1).trans (hR y hy hyR))
            obtain ⟨xstar, hxstar, hstar⟩ := hFmin
            have hopt : GenEmpLik.Coverage.optimalValue X ℓ P = ∫ z, ℓ xstar z ∂P := by
              apply IsLeast.csInf_eq
              exact ⟨Set.mem_image_of_mem _ hxstar, by
                rintro _ ⟨y, hy, rfl⟩
                exact hstar y hy⟩
            let φ : ℝ → ℝ := fun t => (f t).toReal
            have hφone : φ 1 = 0 := by simp [φ, hA.1.map_one]
            have hφcoe : ∀ t : ℝ, 0 < t → (φ t : EReal) = f t := by
              intro t ht
              exact EReal.coe_toReal (hA.1.ne_top_of_pos t ht) (hA.1.ne_bot t)
            have hφconv : ConvexOn ℝ (Set.Ioi 0) φ := by
              refine ⟨convex_Ioi 0, ?_⟩
              intro t ht u hu a b ha hb hab
              have hpos : 0 < a * t + b * u := by
                by_cases ha0 : a = 0
                · have hb1 : b = 1 := by linarith
                  simpa [ha0, hb1] using hu
                · nlinarith [mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) ht,
                    mul_nonneg hb hu.le]
              have hh := hA.1.convex t u a ht.le hu.le ha (by linarith)
              have hb' : 1 - a = b := by linarith
              rw [hb'] at hh
              apply EReal.coe_le_coe_iff.mp
              simpa only [smul_eq_mul, EReal.coe_add, EReal.coe_mul, hφcoe t ht,
                hφcoe u hu, hφcoe (a * t + b * u) hpos] using hh
            obtain ⟨a, b, ha, ha1, hb1, hdiff, hderiv, hderiv2⟩ := hA.2.2
            have hφderiv : HasDerivAt φ 0 1 := by
              have hd := (hdiff.differentiableOn (by norm_num))
                1 (show 1 ∈ Set.Ioo a b from ⟨ha1, hb1⟩)
              have hh := hd.differentiableAt (Ioo_mem_nhds ha1 hb1)
              simpa only [φ, hderiv] using hh.hasDerivAt
            have hφnonneg : ∀ t : ℝ, 0 < t → 0 ≤ φ t := by
              intro t ht
              rcases lt_trichotomy t 1 with hlt | heq | hgt
              · have hh := hφconv.slope_le_of_hasDerivAt ht (by norm_num : 1 ∈ Set.Ioi (0 : ℝ)) hlt hφderiv
                rw [slope_def_field, hφone] at hh
                have hh' := (div_le_iff₀ (sub_pos.mpr hlt)).mp hh
                linarith
              · simp [heq, hφone]
              · have hh := hφconv.le_slope_of_hasDerivAt (by norm_num : 1 ∈ Set.Ioi (0 : ℝ)) ht hgt hφderiv
                rw [slope_def_field, hφone] at hh
                have hh' := (le_div_iff₀ (sub_pos.mpr hgt)).mp hh
                linarith
            have hfnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
              intro t ht
              rcases ht.eq_or_lt with hzero | hpos
              · subst t
                by_cases htop : f 0 = ⊤
                · simp [htop]
                have hf0 : ((f 0).toReal : EReal) = f 0 := EReal.coe_toReal htop (hA.1.ne_bot 0)
                have hh := hA.1.convex 0 1 (1 / 2) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num)
                norm_num [hA.1.map_one] at hh
                rw [← hf0, ← hφcoe (1 / 2) (by norm_num), ← EReal.coe_mul] at hh
                have hh' := EReal.coe_le_coe_iff.mp hh
                have hp := hφnonneg (1 / 2) (by norm_num)
                have hreal : 0 ≤ (f 0).toReal := by linarith
                rw [← hf0]
                exact EReal.coe_nonneg.mpr hreal
              · rw [← hφcoe t hpos]
                exact EReal.coe_nonneg.mpr (hφnonneg t hpos)
            have hφstrictloc : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
                StrictConvexOn ℝ (Set.Ioo (1 - r) (1 + r)) φ := by
              have hdc : ContinuousOn (deriv (deriv φ)) (Set.Ioo a b) :=
                ((hdiff.deriv_of_isOpen isOpen_Ioo (m := 2) (by norm_num)).deriv_of_isOpen
                  isOpen_Ioo (m := 1) (by norm_num)).continuousOn
              have hd2 : deriv (deriv φ) 1 = 2 := by
                simpa only [iteratedDeriv_succ, iteratedDeriv_zero, φ] using hderiv2
              have hct := hdc.continuousAt (Ioo_mem_nhds ha1 hb1)
              have hev : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < deriv (deriv φ) t :=
                hct.eventually (Ioi_mem_nhds (by rw [hd2]; norm_num))
              obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
                (Filter.inter_mem (Filter.inter_mem hev (Ioo_mem_nhds ha1 hb1))
                  (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1)))
              let r' := min (r / 2) (1 / 2)
              have hr' : 0 < r' := lt_min (by linarith) (by norm_num)
              refine ⟨r', hr', (min_le_right _ _).trans_lt (by norm_num), ?_⟩
              have hmem : ∀ t ∈ Set.Ioo (1 - r') (1 + r'), t ∈ Metric.ball (1 : ℝ) r := by
                intro t ht
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                have he : r' ≤ r / 2 := min_le_left _ _
                constructor <;> linarith [ht.1, ht.2]
              apply strictConvexOn_of_deriv2_pos (convex_Ioo _ _)
                (hdiff.continuousOn.mono (fun t ht => (hsub (hmem t ht)).1.2))
              intro t ht
              exact (hsub (hmem t (interior_subset ht))).1.1
            have hφposloc : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
                ∀ t ∈ Set.Ioo (1 - r) (1 + r), t ≠ 1 → 0 < φ t := by
              obtain ⟨r, hr, hr1, hstrict⟩ := hφstrictloc
              refine ⟨r, hr, hr1, ?_⟩
              intro t ht hne
              have ht0 : 0 < t := by linarith [ht.1]
              have htmin := hφnonneg t ht0
              by_contra hnot
              have hzero : φ t = 0 := le_antisymm (le_of_not_gt hnot) htmin
              have hmid := hstrict.2 ht (show 1 ∈ Set.Ioo (1 - r) (1 + r) from by constructor <;> linarith)
                hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
              have hmid0 := hφnonneg ((1 / 2 : ℝ) * t + (1 / 2 : ℝ) * 1) (by linarith)
              simp only [smul_eq_mul, hzero, hφone, mul_zero, add_zero] at hmid
              exact not_lt_of_ge hmid0 hmid
            have hfbarrier : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
                ∀ t : ℝ, 0 ≤ t → f t ≠ ⊤ → |t - 1| ≤ η + C * φ t := by
              clear * - hφposloc hfnonneg hA hφcoe
              intro η hη
              obtain ⟨r, hr, hr1, hpos⟩ := hφposloc
              let k := min (η / 2) (r / 2)
              have hk : 0 < k := lt_min (by linarith) (by linarith)
              have hkr : k < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
              have hkη : k ≤ η := (min_le_left _ _).trans (by linarith)
              have hk1 : k < 1 := hkr.trans hr1
              have hL : 0 < φ (1 - k) := hpos (1 - k) (by constructor <;> linarith) (by linarith)
              have hR : 0 < φ (1 + k) := hpos (1 + k) (by constructor <;> linarith) (by linarith)
              let C := max (k / φ (1 - k)) (k / φ (1 + k))
              have hCpos : 0 < C := lt_of_lt_of_le (div_pos hk hL) (le_max_left _ _)
              refine ⟨C, hCpos, ?_⟩
              intro t ht hfin
              have htcoe : (φ t : EReal) = f t := EReal.coe_toReal hfin (hA.1.ne_bot t)
              have htnonneg : 0 ≤ φ t := EReal.toReal_nonneg (hfnonneg t ht)
              by_cases hleft : t ≤ 1 - k
              · have hden : 0 < 1 - t := by linarith
                have hθ : 0 ≤ k / (1 - t) := (div_pos hk hden).le
                have hθ1 : k / (1 - t) ≤ 1 := (div_le_one hden).mpr (by linarith)
                have heq : k / (1 - t) * t + (1 - k / (1 - t)) * 1 = 1 - k := by
                  field_simp [ne_of_gt hden]
                  <;> ring
                have hh := hA.1.convex t 1 (k / (1 - t)) ht (by norm_num) hθ hθ1
                rw [heq, hA.1.map_one, mul_zero, add_zero, ← htcoe,
                  ← hφcoe (1 - k) (by linarith), ← EReal.coe_mul] at hh
                have hh' := EReal.coe_le_coe_iff.mp hh
                have hbar : (1 - t) * φ (1 - k) ≤ k * φ t := by
                  rw [div_mul_eq_mul_div] at hh'
                  simpa only [mul_comm] using (le_div_iff₀ hden).mp hh'
                have hbound : 1 - t ≤ C * φ t := calc
                  1 - t ≤ (k * φ t) / φ (1 - k) := (le_div_iff₀ hL).mpr hbar
                  _ = (k / φ (1 - k)) * φ t := by ring
                  _ ≤ C * φ t := mul_le_mul_of_nonneg_right (le_max_left _ _) htnonneg
                rw [abs_of_nonpos (by linarith : t - 1 ≤ 0)]
                linarith
              · by_cases hright : 1 + k ≤ t
                · have hden : 0 < t - 1 := by linarith
                  have hθ : 0 ≤ k / (t - 1) := (div_pos hk hden).le
                  have hθ1 : k / (t - 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
                  have heq : k / (t - 1) * t + (1 - k / (t - 1)) * 1 = 1 + k := by
                    field_simp [ne_of_gt hden]
                    <;> ring
                  have hh := hA.1.convex t 1 (k / (t - 1)) ht (by norm_num) hθ hθ1
                  rw [heq, hA.1.map_one, mul_zero, add_zero, ← htcoe,
                    ← hφcoe (1 + k) (by linarith), ← EReal.coe_mul] at hh
                  have hh' := EReal.coe_le_coe_iff.mp hh
                  have hbar : (t - 1) * φ (1 + k) ≤ k * φ t := by
                    rw [div_mul_eq_mul_div] at hh'
                    simpa only [mul_comm] using (le_div_iff₀ hden).mp hh'
                  have hbound : t - 1 ≤ C * φ t := calc
                    t - 1 ≤ (k * φ t) / φ (1 + k) := (le_div_iff₀ hR).mpr hbar
                    _ = (k / φ (1 + k)) * φ t := by ring
                    _ ≤ C * φ t := mul_le_mul_of_nonneg_right (le_max_right _ _) htnonneg
                  rw [abs_of_nonneg (by linarith : 0 ≤ t - 1)]
                  linarith
                · have habs : |t - 1| ≤ k := abs_le.mpr ⟨by linarith, by linarith⟩
                  exact habs.trans (by nlinarith [mul_nonneg hCpos.le htnonneg])
            have huniform : ∀ n : ℕ, 0 < n →
                (fun _ : Fin n => (1 : ℝ) / n) ∈
                  PhiDivRobust.Counterpart.probUncertaintySet f
                    (fun _ : Fin n => (1 : ℝ) / n) (ρ / n) := by
              intro n hn
              have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
              refine ⟨fun i => le_of_lt (one_div_pos.mpr hn'), ?_, ?_⟩
              · simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hn']
              · simp only [PhiDivRobust.Counterpart.phiDiv,
                  div_self (ne_of_gt (one_div_pos.mpr hn')), hA.1.map_one, mul_zero,
                  Finset.sum_const_zero]
                exact EReal.coe_nonneg.mpr (div_nonneg hρ hn'.le)
            have hcoeSum : ∀ {n : ℕ} (v : Fin n → ℝ), ((∑ i, v i : ℝ) : EReal) = ∑ i, (v i : EReal) := by
              intro n v
              have hall : ∀ s : Finset (Fin n), ((∑ i ∈ s, v i : ℝ) : EReal) = ∑ i ∈ s, (v i : EReal) := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]
              exact hall Finset.univ
            have hweights : ∀ {n : ℕ}, 0 < n →
                ∀ p ∈ PhiDivRobust.Counterpart.probUncertaintySet f
                  (fun _ : Fin n => (1 : ℝ) / n) (ρ / n),
                (∀ i, f ((n : ℝ) * p i) ≠ ⊤) ∧
                  (∑ i, φ ((n : ℝ) * p i)) ≤ ρ := by
              intro n hn p hp
              have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
              have hq : (0 : EReal) < ((1 : ℝ) / n : ℝ) := EReal.coe_pos.mpr (one_div_pos.mpr hn')
              have hterm : ∀ i : Fin n, 0 ≤ (((1 : ℝ) / n : ℝ) : EReal) * f ((n : ℝ) * p i) := by
                intro i
                exact EReal.mul_nonneg hq.le (hfnonneg _ (mul_nonneg hn'.le (hp.1 i)))
              have hdiv : (∑ i, (((1 : ℝ) / n : ℝ) : EReal) * f ((n : ℝ) * p i)) ≤ ((ρ / n : ℝ) : EReal) := by
                simpa only [PhiDivRobust.Counterpart.phiDiv, div_div_eq_mul_div, div_one, mul_comm (p _) (n : ℝ)] using hp.2.2
              have hle : ∀ i : Fin n,
                  (((1 : ℝ) / n : ℝ) : EReal) * f ((n : ℝ) * p i) ≤ ((ρ / n : ℝ) : EReal) := by
                intro i
                exact (Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)).trans hdiv
              have hfin : ∀ i : Fin n, f ((n : ℝ) * p i) ≠ ⊤ := by
                intro i htop
                have hh := hle i
                rw [htop, EReal.mul_top_of_pos hq] at hh
                exact EReal.coe_ne_top (ρ / n) (top_le_iff.mp hh)
              refine ⟨hfin, ?_⟩
              have hcoe : ∀ i : Fin n, (φ ((n : ℝ) * p i) : EReal) = f ((n : ℝ) * p i) := by
                intro i
                exact EReal.coe_toReal (hfin i) (hA.1.ne_bot _)
              have hsum : (((∑ i, (1 / (n : ℝ)) * φ ((n : ℝ) * p i)) : ℝ) : EReal) =
                  ∑ i, (((1 : ℝ) / n : ℝ) : EReal) * f ((n : ℝ) * p i) := by
                trans ∑ i : Fin n, ((((1 / (n : ℝ)) * φ ((n : ℝ) * p i)) : ℝ) : EReal)
                · exact hcoeSum _
                · apply Finset.sum_congr rfl
                  intro i hi
                  rw [EReal.coe_mul, hcoe i]
              have hsumreal := EReal.coe_le_coe_iff.mp (hsum.symm ▸ hdiv)
              rw [← Finset.mul_sum, one_div, ← div_eq_inv_mul] at hsumreal
              exact (div_le_div_iff_of_pos_right hn').mp hsumreal
            have htv : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
                ∀ {n : ℕ}, 0 < n →
                ∀ p ∈ PhiDivRobust.Counterpart.probUncertaintySet f
                  (fun _ : Fin n => (1 : ℝ) / n) (ρ / n),
                (n : ℝ)⁻¹ * (∑ i, |(n : ℝ) * p i - 1|) ≤ η + C * ρ / n := by
              clear * - hfbarrier hweights
              intro η hη
              obtain ⟨C, hC, hbound⟩ := hfbarrier η hη
              refine ⟨C, hC, ?_⟩
              intro n hn p hp
              have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
              have hw := hweights hn p hp
              have hs : (∑ i, |(n : ℝ) * p i - 1|) ≤ (n : ℝ) * η + C * ρ := by
                calc
                  (∑ i, |(n : ℝ) * p i - 1|) ≤ ∑ i : Fin n, (η + C * φ ((n : ℝ) * p i)) :=
                    Finset.sum_le_sum fun i _ => hbound _ (mul_nonneg hn'.le (hp.1 i)) (hw.1 i)
                  _ = (n : ℝ) * η + C * (∑ i, φ ((n : ℝ) * p i)) := by
                    simp [Finset.sum_add_distrib, Finset.mul_sum, nsmul_eq_mul]
                  _ ≤ (n : ℝ) * η + C * ρ := by gcongr; exact hw.2
              have hh := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn'.le)
              calc
                (n : ℝ)⁻¹ * (∑ i, |(n : ℝ) * p i - 1|) ≤ (n : ℝ)⁻¹ * ((n : ℝ) * η + C * ρ) := hh
                _ = η + C * ρ / n := by field_simp <;> ring
            obtain ⟨C₁, hC₁, hbar₁⟩ := hfbarrier 1 (by norm_num)
            let M := 1 + C₁ * ρ
            have hM : 0 < M := by dsimp [M]; nlinarith
            have hweightbound : ∀ {n : ℕ}, 0 < n →
                ∀ p ∈ PhiDivRobust.Counterpart.probUncertaintySet f
                  (fun _ : Fin n => (1 : ℝ) / n) (ρ / n),
                ∀ i : Fin n, |(n : ℝ) * p i - 1| ≤ M := by
              clear * - hbar₁ hweights hfnonneg hC₁ hρ
              intro n hn p hp i
              have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
              have hw := hweights hn p hp
              have hφi : φ ((n : ℝ) * p i) ≤ ρ :=
                (Finset.single_le_sum (fun j _ => EReal.toReal_nonneg
                  (hfnonneg _ (mul_nonneg hn'.le (hp.1 j)))) (Finset.mem_univ i)).trans hw.2
              exact (hbar₁ _ (mul_nonneg hn'.le (hp.1 i)) (hw.1 i)).trans
                (by dsimp [M]; nlinarith)
            have hbounded : ∀ {n : ℕ} (z : Fin n → ℝ),
                BddAbove ((fun p : Fin n → ℝ => ∑ i, p i * z i) ''
                  PhiDivRobust.Counterpart.probUncertaintySet f
                    (fun _ : Fin n => (1 : ℝ) / n) (ρ / n)) := by
              intro n z
              refine ⟨∑ i, |z i|, ?_⟩
              rintro _ ⟨p, hp, rfl⟩
              have hp1 : ∀ i, p i ≤ 1 := by
                intro i
                rw [← hp.2.1]
                exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
              exact Finset.sum_le_sum fun i _ =>
                calc
                  p i * z i ≤ p i * |z i| := mul_le_mul_of_nonneg_left (le_abs_self _) (hp.1 i)
                  _ ≤ 1 * |z i| := mul_le_mul_of_nonneg_right (hp1 i) (abs_nonneg _)
                  _ = |z i| := one_mul _
            have hmean_le : ∀ {n : ℕ}, 0 < n → ∀ z : Fin n → ℝ,
                VarianceRegularization.Expansion.empMean z ≤ GenEmpLik.Expansion.robustMean f ρ z := by
              intro n hn z
              unfold GenEmpLik.Expansion.robustMean
              have hmem := Set.mem_image_of_mem (fun p : Fin n → ℝ => ∑ i, p i * z i) (huniform n hn)
              have h := le_csSup (hbounded z) hmem
              simpa only [VarianceRegularization.Expansion.empMean, one_div, ← Finset.mul_sum] using h
            have hexptail : ∀ t : ℝ, 0 < t → ∃ K : ℝ, 0 < K ∧
                ∀ a : ℝ, 0 ≤ a → a ≤ K + t * a ^ (1 + ε) := by
              intro t ht
              obtain ⟨R, hR⟩ := (tendsto_atTop_atTop.mp (tendsto_rpow_atTop hε)) (1 / t)
              let K := max 1 R
              have hK : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
              refine ⟨K, hK, ?_⟩
              intro a ha
              by_cases haK : a ≤ K
              · exact haK.trans (le_add_of_nonneg_right (mul_nonneg ht.le (Real.rpow_nonneg ha _)))
              · have ha0 : 0 < a := hK.trans (lt_of_not_ge haK)
                have hpow := hR a ((le_max_right _ _).trans (le_of_lt (lt_of_not_ge haK)))
                have hpow' : 1 ≤ t * a ^ ε := by
                  have hh := (div_le_iff₀ ht).mp hpow
                  nlinarith
                have hmul := mul_le_mul_of_nonneg_left hpow' ha
                rw [Real.rpow_add ha0, Real.rpow_one]
                nlinarith
            have hrobclip : ∀ {n : ℕ}, 0 < n → ∀ z : Fin n → ℝ,
                ∀ K t η C : ℝ, 0 ≤ K → 0 ≤ t →
                (∀ a : ℝ, 0 ≤ a → a ≤ K + t * a ^ (1 + ε)) →
                (∀ p ∈ PhiDivRobust.Counterpart.probUncertaintySet f
                  (fun _ : Fin n => (1 : ℝ) / n) (ρ / n),
                  (n : ℝ)⁻¹ * (∑ i, |(n : ℝ) * p i - 1|) ≤ η + C * ρ / n) →
                GenEmpLik.Expansion.robustMean f ρ z ≤
                  VarianceRegularization.Expansion.empMean z + K * (η + C * ρ / n) +
                  M * t * VarianceRegularization.Expansion.empMean (fun i => |z i| ^ (1 + ε)) := by
              clear * - huniform hweightbound
              intro n hn z K t η C hK ht htail hTV
              have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
              unfold GenEmpLik.Expansion.robustMean
              apply csSup_le (Set.Nonempty.image _ ⟨_, huniform n hn⟩)
              rintro _ ⟨p, hp, rfl⟩
              have hpoint : ∀ i : Fin n, ((n : ℝ) * p i - 1) * z i ≤
                  K * |(n : ℝ) * p i - 1| + M * t * |z i| ^ (1 + ε) := by
                intro i
                calc
                  ((n : ℝ) * p i - 1) * z i ≤ |(n : ℝ) * p i - 1| * |z i| := by
                    rw [← abs_mul]
                    exact le_abs_self _
                  _ ≤ |(n : ℝ) * p i - 1| * (K + t * |z i| ^ (1 + ε)) :=
                    mul_le_mul_of_nonneg_left (htail _ (abs_nonneg _)) (abs_nonneg _)
                  _ ≤ K * |(n : ℝ) * p i - 1| + M * t * |z i| ^ (1 + ε) := by
                    have hh := mul_le_mul_of_nonneg_right (hweightbound hn p hp i)
                      (mul_nonneg ht (Real.rpow_nonneg (abs_nonneg (z i)) (1 + ε)))
                    calc
                      _ = K * |(n : ℝ) * p i - 1| + |(n : ℝ) * p i - 1| * (t * |z i| ^ (1 + ε)) := by ring
                      _ ≤ K * |(n : ℝ) * p i - 1| + M * (t * |z i| ^ (1 + ε)) := add_le_add_right hh _
                      _ = _ := by ring
              have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
              have hsum' := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn'.le)
              have hmain : (∑ i, p i * z i) = VarianceRegularization.Expansion.empMean z +
                  (n : ℝ)⁻¹ * (∑ i, ((n : ℝ) * p i - 1) * z i) := by
                unfold VarianceRegularization.Expansion.empMean
                have heqsum : (∑ i, ((n : ℝ) * p i - 1) * z i) =
                    (n : ℝ) * (∑ i, p i * z i) - ∑ i, z i := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
                rw [heqsum]
                field_simp
                <;> ring
              change (∑ i, p i * z i) ≤ _
              rw [hmain]
              have heq : (n : ℝ)⁻¹ * (∑ i, (K * |(n : ℝ) * p i - 1| + M * t * |z i| ^ (1 + ε))) =
                  K * ((n : ℝ)⁻¹ * ∑ i, |(n : ℝ) * p i - 1|) +
                  M * t * VarianceRegularization.Expansion.empMean (fun i => |z i| ^ (1 + ε)) := by
                simp only [VarianceRegularization.Expansion.empMean, Finset.sum_add_distrib, ← Finset.mul_sum]
                ring
              rw [heq] at hsum'
              have hTV' := mul_le_mul_of_nonneg_left (hTV p hp) hK
              linarith
            have hpointwise : ∀ x ∈ X, ∀ᵐ ω ∂μ,
                Tendsto (fun n : ℕ => robustRisk ℓ f ρ (fun i : Fin n => ξ i ω) x)
                  atTop (𝓝 (∫ z, ℓ x z ∂P)) := by
              clear * - hlosslaw hmomentlaw hmean_le hexptail hrobclip hM htv
              intro x hx
              filter_upwards [hlosslaw x hx, hmomentlaw x hx] with ω hL hMom
              let z : (n : ℕ) → Fin n → ℝ := fun n i => ℓ x (ξ i ω)
              let B := |∫ w, |ℓ x w| ^ (1 + ε) ∂P| + 1
              have hB : 0 < B := by dsimp [B]; linarith [abs_nonneg (∫ w, |ℓ x w| ^ (1 + ε) ∂P)]
              have hmombound : ∀ᶠ n in atTop,
                  VarianceRegularization.Expansion.empMean (fun i => |z n i| ^ (1 + ε)) ≤ B := by
                apply (hMom.eventually (Iio_mem_nhds (show (∫ w, |ℓ x w| ^ (1 + ε) ∂P) < B from by
                  dsimp [B]; linarith [le_abs_self (∫ w, |ℓ x w| ^ (1 + ε) ∂P)]))).mono
                intro n hn
                exact hn.le
              have herror : Tendsto (fun n => GenEmpLik.Expansion.robustMean f ρ (z n) -
                  VarianceRegularization.Expansion.empMean (z n)) atTop (𝓝 0) := by
                apply tendsto_order.mpr
                constructor
                · intro c hc
                  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
                  have hh := hmean_le hn (z n)
                  linarith
                · intro c hc
                  let t := c / (4 * M * B)
                  have ht : 0 < t := div_pos hc (by positivity)
                  obtain ⟨K, hK, htail⟩ := hexptail t ht
                  let η := c / (4 * K)
                  have hη : 0 < η := div_pos hc (by positivity)
                  obtain ⟨C, hC, hTV⟩ := htv η hη
                  have hfrac : Tendsto (fun n : ℕ => C * ρ / (n : ℝ)) atTop (𝓝 0) := by
                    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
                  have hsmall := hfrac.eventually (Iio_mem_nhds hη)
                  filter_upwards [eventually_gt_atTop (0 : ℕ), hmombound, hsmall] with n hn hMn hsn
                  have hh := hrobclip hn (z n) K t η C hK.le ht.le htail (fun p hp => hTV hn p hp)
                  have hmb := mul_le_mul_of_nonneg_left hMn (mul_nonneg hM.le ht.le)
                  have heq₁ : K * η = c / 4 := by dsimp [η]; field_simp <;> ring
                  have heq₂ : M * t * B = c / 4 := by dsimp [t]; field_simp <;> ring
                  have hκ := mul_lt_mul_of_pos_left hsn hK
                  nlinarith
              have ht := hL.add herror
              simpa only [add_zero, z, robustRisk, add_sub_cancel] using ht
            have hsampleconv : ∀ᵐ ω ∂μ, ∀ i : ℕ,
                ConvexOn ℝ X (fun x => ℓ x (ξ i ω)) := by
              apply ae_all_iff.mpr
              intro i
              have hh : ∀ᵐ z ∂(μ.map (ξ i)), ConvexOn ℝ X (fun x => ℓ x z) := by
                rw [(hξident i).map_eq]
                exact hD.2.mono fun z hz => hz.2.2
              exact ae_of_ae_map (hξmeas i).aemeasurable hh
            have hrobconv : ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 < n →
                ConvexOn ℝ X (robustRisk ℓ f ρ (fun i : Fin n => ξ i ω)) := by
              clear * - hsampleconv hD huniform hbounded
              filter_upwards [hsampleconv] with ω hω
              intro n hn
              refine ⟨hD.1, ?_⟩
              intro x hx y hy a b ha hb hab
              unfold robustRisk GenEmpLik.Expansion.robustMean
              apply csSup_le
                (Set.Nonempty.image _ ⟨_, huniform n hn⟩)
              rintro _ ⟨p, hp, rfl⟩
              calc
                (∑ i : Fin n, p i * ℓ (a • x + b • y) (ξ i ω)) ≤
                    ∑ i : Fin n, p i * (a * ℓ x (ξ i ω) + b * ℓ y (ξ i ω)) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  exact mul_le_mul_of_nonneg_left ((hω i).2 hx hy ha hb hab) (hp.1 i)
                _ = a * (∑ i : Fin n, p i * ℓ x (ξ i ω)) + b * (∑ i : Fin n, p i * ℓ y (ξ i ω)) := by
                  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
                _ ≤ a * sSup ((fun q : Fin n → ℝ => ∑ i, q i * ℓ x (ξ i ω)) ''
                      PhiDivRobust.Counterpart.probUncertaintySet f (fun _ : Fin n => (1 : ℝ) / n) (ρ / n)) +
                    b * sSup ((fun q : Fin n → ℝ => ∑ i, q i * ℓ y (ξ i ω)) ''
                      PhiDivRobust.Counterpart.probUncertaintySet f (fun _ : Fin n => (1 : ℝ) / n) (ρ / n)) := by
                  exact add_le_add
                    (mul_le_mul_of_nonneg_left (le_csSup (hbounded _) (Set.mem_image_of_mem _ hp)) ha)
                    (mul_le_mul_of_nonneg_left (le_csSup (hbounded _) (Set.mem_image_of_mem _ hp)) hb)
            have hrobcont : ∀ n : ℕ, Continuous (GenEmpLik.Expansion.robustMean (n := n) f ρ) := by
              clear * - hbounded
              intro n
              let U := PhiDivRobust.Counterpart.probUncertaintySet f (fun _ : Fin n => (1 : ℝ) / n) (ρ / n)
              by_cases hU : U.Nonempty
              · apply (LipschitzWith.of_le_add_mul' 1 (f := GenEmpLik.Expansion.robustMean (n := n) f ρ) ?_).continuous
                intro z w
                unfold GenEmpLik.Expansion.robustMean
                apply csSup_le (hU.image _)
                rintro _ ⟨p, hp, rfl⟩
                have hw := le_csSup (hbounded w) (Set.mem_image_of_mem (fun p : Fin n → ℝ => ∑ i, p i * w i) hp)
                have hdiff : (∑ i, p i * (z i - w i)) ≤ ‖z - w‖ := by
                  calc
                    (∑ i, p i * (z i - w i)) ≤ ∑ i, p i * ‖z - w‖ := by
                      apply Finset.sum_le_sum
                      intro i hi
                      apply mul_le_mul_of_nonneg_left _ (hp.1 i)
                      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (z - w) i)
                    _ = ‖z - w‖ := by rw [← Finset.sum_mul, hp.2.1, one_mul]
                have heq : (∑ i, p i * z i) = (∑ i, p i * w i) + (∑ i, p i * (z i - w i)) := by
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
                change (∑ i, p i * z i) ≤ _
                rw [heq, one_mul, dist_eq_norm]
                linarith
              · have hUempty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hU
                have heq : GenEmpLik.Expansion.robustMean (n := n) f ρ = fun _ => 0 := by
                  funext z
                  simp only [GenEmpLik.Expansion.robustMean, show PhiDivRobust.Counterpart.probUncertaintySet f
                    (fun _ : Fin n => (1 : ℝ) / n) (ρ / n) = ∅ from hUempty, Set.image_empty, Real.sSup_empty]
                rw [heq]
                exact continuous_const
            have hrobmeas : ∀ x ∈ X, ∀ n : ℕ,
                Measurable (fun ω => robustRisk ℓ f ρ (fun i : Fin n => ξ i ω) x) := by
              intro x hx n
              exact (hrobcont n).measurable.comp (measurable_pi_lambda _ fun i => (hℓmeas x hx).comp (hξmeas i))
            have hpointprob : ∀ x ∈ X, ∀ η : ℝ, 0 < η →
                Tendsto (fun n : ℕ => μ {ω | η ≤ |robustRisk ℓ f ρ (fun i : Fin n => ξ i ω) x - (∫ z, ℓ x z ∂P)|})
                  atTop (𝓝 0) := by
              intro x hx η hη
              have hh := tendstoInMeasure_of_tendsto_ae
                (fun n => (hrobmeas x hx n).aestronglyMeasurable) (hpointwise x hx)
              simpa only [Real.norm_eq_abs] using (tendstoInMeasure_iff_norm.mp hh) η hη
            have hfiniteprob : ∀ s : Finset (EuclideanSpace ℝ (Fin d)), (↑s : Set _) ⊆ X →
                ∀ η : ℝ, 0 < η →
                Tendsto (fun n : ℕ => μ {ω | ∃ x ∈ s,
                  η ≤ |robustRisk ℓ f ρ (fun i : Fin n => ξ i ω) x - (∫ z, ℓ x z ∂P)|}) atTop (𝓝 0) := by
              clear * - hpointprob
              intro s hs η hη
              have hsum : Tendsto (fun n : ℕ => ∑ x ∈ s, μ {ω |
                  η ≤ |robustRisk ℓ f ρ (fun i : Fin n => ξ i ω) x - (∫ z, ℓ x z ∂P)|}) atTop (𝓝 0) := by
                simpa only [Finset.sum_const_zero] using tendsto_finsetSum s (fun x hx => hpointprob x (hs hx) η hη)
              apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => bot_le) (fun n => ?_)
              have heq : {ω : Ω | ∃ x ∈ s,
                  η ≤ |robustRisk ℓ f ρ (fun i : Fin n => ξ i ω) x - (∫ z, ℓ x z ∂P)|} =
                  ⋃ x ∈ s, {ω : Ω |
                    η ≤ |robustRisk ℓ f ρ (fun i : Fin n => ξ i ω) x - (∫ z, ℓ x z ∂P)|} := by
                ext ω
                simp
              rw [heq]
              exact measure_biUnion_finset_le (μ := μ) s _
            have hlocal : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
                [FiniteDimensional ℝ E] (S : Set E) (F : E → ℝ), ConvexOn ℝ S F →
                ∀ x ∈ interior S, ∀ e : ℝ, 0 < e → ∃ s : Finset E, (↑s : Set E) ⊆ S ∧
                ∃ η : ℝ, 0 < η ∧ ∃ r : ℝ, 0 < r ∧
                  ∀ H : E → ℝ, ConvexOn ℝ S H → (∀ y ∈ s, |H y - F y| < η) →
                  ∀ y : E, dist y x < r → |H y - F x| < e := by
              clear * -
              intro E _ _ _ S F hF x hx e he
              have hcont : ContinuousAt F x :=
                hF.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
              have hU : interior S ∩ {y | |F y - F x| < e / 8} ∈ 𝓝 x := by
                apply inter_mem (isOpen_interior.mem_nhds hx)
                have hh := (hcont.sub continuousAt_const).abs.eventually (Iio_mem_nhds (show |F x - F x| < e / 8 by simpa using (by linarith : (0 : ℝ) < e / 8)))
                exact hh
              obtain ⟨b, hxb, hbU⟩ := exists_mem_interior_convexHull_affineBasis hU
              obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxb)
              let s := insert x (Finset.univ.image b)
              have hbS : Set.range b ⊆ S := fun y hy => interior_subset (hbU (subset_convexHull ℝ _ hy)).1
              have hsS : (↑s : Set E) ⊆ S := by
                intro y hy
                simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
                rcases hy with rfl | ⟨i, rfl⟩
                · exact interior_subset hx
                · exact hbS ⟨i, rfl⟩
              refine ⟨s, hsS, e / 8, by linarith, r, hr, ?_⟩
              intro H hH hclose y hy
              have hupper : ∀ z ∈ convexHull ℝ (Set.range b), H z < F x + e / 4 := by
                intro z hz
                obtain ⟨w, hw, hzw⟩ := hH.exists_ge_of_mem_convexHull hbS hz
                obtain ⟨i, rfl⟩ := hw
                have hclosei := hclose (b i) (by simp [s])
                have hFi := (hbU (subset_convexHull ℝ _ (show b i ∈ Set.range b from ⟨i, rfl⟩))).2
                have hupperi := (abs_lt.mp hclosei).2
                have hupperF := (abs_lt.mp (show |F (b i) - F x| < e / 8 from hFi)).2
                linarith
              have hyb : y ∈ convexHull ℝ (Set.range b) := interior_subset (hrb hy)
              have hyS : y ∈ S := (hbU hyb).1 |> interior_subset
              let y' := x + x - y
              have hy'dist : dist y' x = dist y x := by
                rw [dist_eq_norm, dist_eq_norm]
                have hh : y' - x = -(y - x) := by dsimp [y']; abel
                rw [hh, norm_neg]
              have hy'b : y' ∈ convexHull ℝ (Set.range b) :=
                interior_subset (hrb (by simpa only [Metric.mem_ball, hy'dist] using hy))
              have hy'S : y' ∈ S := interior_subset (hbU hy'b).1
              have hmid : H x ≤ (1 / 2 : ℝ) * H y + (1 / 2 : ℝ) * H y' := by
                have hh := hH.2 hyS hy'S (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
                have heq : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y' = x := by
                  dsimp [y']
                  module
                simpa only [heq, smul_eq_mul] using hh
              have hclosex := hclose x (by simp [s])
              have hxlower := (abs_lt.mp hclosex).1
              have hyupper := hupper y hyb
              have hy'upper := hupper y' hy'b
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            have hboundary : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
                [FiniteDimensional ℝ E] (S : Set E) (F : E → ℝ), ConvexOn ℝ S F →
                LowerSemicontinuousOn F S → (interior S).Nonempty →
                ∀ x ∈ S, ∀ e : ℝ, 0 < e → ∃ s : Finset E, (↑s : Set E) ⊆ S ∧
                ∃ η : ℝ, 0 < η ∧ ∃ U : Set E, U ∈ 𝓝 x ∧
                  ∀ H : E → ℝ, ConvexOn ℝ S H → (∀ y ∈ s, |H y - F y| < η) →
                  ∀ y ∈ U ∩ S, F x - e < H y := by
              clear * - hlocal
              intro E _ _ _ S F hF hlsc hSne x hx e he
              obtain ⟨c, hc⟩ := hSne
              let A := |F x| + |F c| + 2 * e + 1
              have hApos : 0 < A := by dsimp [A]; linarith [abs_nonneg (F x), abs_nonneg (F c)]
              let q : ℝ → E := fun t => (1 - t) • x + t • c
              have hqcont : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 x) := by
                have hh : ContinuousAt q 0 := by dsimp [q]; fun_prop
                simpa only [q, sub_zero, one_smul, zero_smul, add_zero] using
                  hh.tendsto.mono_left nhdsWithin_le_nhds
              have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 / 2 ∧ t < e / (8 * A) := by
                filter_upwards [self_mem_nhdsWithin,
                  (show ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 / 2 from nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))),
                  (show ∀ᶠ t : ℝ in 𝓝[>] 0, t < e / (8 * A) from nhdsWithin_le_nhds (Iio_mem_nhds (div_pos he (by positivity : 0 < 8 * A))))]
                  with t ht ht1 htA
                exact ⟨ht, ht1, htA⟩
              have hqS : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t ∈ S := by
                filter_upwards [hsmall] with t ht
                exact hF.1 hx (interior_subset hc) (by linarith [ht.2.1]) ht.1.le (by ring)
              have hqF : ∀ᶠ t in 𝓝[>] (0 : ℝ), F x - e / 4 < F (q t) :=
                (hlsc x hx (F x - e / 4) (by linarith)).filter_mono
                  (tendsto_nhdsWithin_iff.mpr ⟨hqcont, hqS⟩)
              obtain ⟨t, ht, hFt⟩ := (hsmall.and hqF).exists
              have ht0 : 0 < t := ht.1
              have ht1 : t < 1 / 2 := ht.2.1
              have htA : t * A < e / 8 := by
                have hh := (lt_div_iff₀ (by positivity : 0 < 8 * A)).mp ht.2.2
                nlinarith
              have hqtint : q t ∈ interior S :=
                hF.1.combo_self_interior_mem_interior hx hc (by linarith) ht0 (by ring)
              obtain ⟨s, hsS, η, hη, r, hr, hcontrol⟩ := hlocal E S F hF (q t) hqtint (e / 8) (by linarith)
              let s' := insert c s
              let η' := min η (e / 8)
              let U := {y : E | dist ((1 - t) • y + t • c) (q t) < r}
              have hU : U ∈ 𝓝 x := by
                have hh : ContinuousAt (fun y : E => (1 - t) • y + t • c) x := by fun_prop
                exact hh.preimage_mem_nhds (Metric.ball_mem_nhds (q t) hr)
              refine ⟨s', ?_, η', lt_min hη (by linarith), U, hU, ?_⟩
              · intro y hy
                simp only [s', Finset.mem_coe, Finset.mem_insert] at hy
                rcases hy with rfl | hy
                · exact interior_subset hc
                · exact hsS hy
              · intro H hH hclose y hy
                have hcloses : ∀ z ∈ s, |H z - F z| < η := by
                  intro z hz
                  exact (hclose z (Finset.mem_insert_of_mem hz)).trans_le (min_le_left _ _)
                have hclc : H c < F c + e / 8 := by
                  have hh := (abs_lt.mp (hclose c (Finset.mem_insert_self _ _))).2
                  have hm : η' ≤ e / 8 := min_le_right _ _
                  linarith
                have hclq := hcontrol H hH hcloses ((1 - t) • y + t • c) hy.1
                have hqlo := (abs_lt.mp hclq).1
                have hcvy := hH.2 hy.2 (interior_subset hc) (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
                simp only [smul_eq_mul] at hcvy
                have htx := mul_le_mul_of_nonneg_left (le_abs_self (F x)) ht0.le
                have htc := mul_le_mul_of_nonneg_left (le_abs_self (F c)) ht0.le
                have htlx := mul_le_mul_of_nonneg_left (neg_abs_le (F x)) ht0.le
                have htlc := mul_le_mul_of_nonneg_left (neg_abs_le (F c)) ht0.le
                have htcH := mul_lt_mul_of_pos_left hclc ht0
                dsimp [A] at htA
                nlinarith
            have hboundaryX : ∀ x ∈ X, ∀ e : ℝ, 0 < e →
                ∃ s : Finset (EuclideanSpace ℝ (Fin d)), (↑s : Set _) ⊆ X ∧
                ∃ η : ℝ, 0 < η ∧ ∃ U : Set (EuclideanSpace ℝ (Fin d)), U ∈ 𝓝 x ∧
                  ∀ H : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ X H →
                  (∀ y ∈ s, |H y - (∫ z, ℓ y z ∂P)| < η) →
                  ∀ y ∈ U ∩ X, (∫ z, ℓ x z ∂P) - e < H y := by
              clear * - hboundary hD hX hxstar hFconv hFlsc
              let A := affineSpan ℝ X
              let p : A := ⟨xstar, subset_affineSpan ℝ X hxstar⟩
              letI : Nonempty X := hX.to_subtype
              letI : Nonempty A := ⟨p⟩
              let eA := (AffineIsometryEquiv.constVSub ℝ p).symm
              let T := A.subtype.comp eA.toAffineEquiv.toAffineMap
              let S : Set A.direction := T ⁻¹' X
              let F : A.direction → ℝ := fun v => ∫ z, ℓ (T v) z ∂P
              have hSconv : Convex ℝ S := hD.1.affine_preimage T
              have hSspan : affineSpan ℝ S = ⊤ := by
                change affineSpan ℝ (eA.toAffineEquiv ⁻¹' ((↑) ⁻¹' X : Set A)) = ⊤
                rw [← AffineSubspace.comap_span, affineSpan_coe_preimage_eq_top, AffineSubspace.comap_top]
              have hSint : (interior S).Nonempty :=
                hSconv.interior_nonempty_iff_affineSpan_eq_top.mpr hSspan
              have hFconv' : ConvexOn ℝ S F := hFconv.comp_affineMap T
              have hTcont : Continuous T := by
                exact continuous_subtype_val.comp eA.continuous
              have hFlsc' : LowerSemicontinuousOn F S :=
                hFlsc.comp hTcont.continuousOn (fun v hv => hv)
              intro x hx e he
              let vx := eA.symm (⟨x, subset_affineSpan ℝ X hx⟩ : A)
              have hTx : T vx = x := by simp [T, vx]
              have hvx : vx ∈ S := by change T vx ∈ X; rwa [hTx]
              obtain ⟨s, hsS, η, hη, U, hU, hcontrol⟩ :=
                hboundary A.direction S F hFconv' hFlsc' hSint vx hvx e he
              obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
              refine ⟨s.image T, ?_, η, hη, Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
              · intro y hy
                rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
                exact hsS hv
              · intro H hH hclose y hy
                let vy := eA.symm (⟨y, subset_affineSpan ℝ X hy.2⟩ : A)
                have hTy : T vy = y := by simp [T, vy]
                have hvy : vy ∈ S := by change T vy ∈ X; rw [hTy]; exact hy.2
                have hdist : dist vy vx = dist y x := by
                  rw [← eA.isometry.dist_eq vy vx]
                  simp only [vy, vx, eA.apply_symm_apply, Subtype.dist_eq]
                have hvyU : vy ∈ U := hrU (by simpa only [Metric.mem_ball, hdist] using hy.1)
                have hc := hcontrol (H ∘ T) (hH.comp_affineMap T)
                  (fun v hv => hclose (T v) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)) vy ⟨hvyU, hvy⟩
                simpa only [F, Function.comp_apply, hTx, hTy] using hc
            have hcompactcontrol : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ X →
                ∀ a : ℝ, (∀ x ∈ K, a < ∫ z, ℓ x z ∂P) →
                ∃ s : Finset (EuclideanSpace ℝ (Fin d)), (↑s : Set _) ⊆ X ∧
                ∃ η : ℝ, 0 < η ∧
                  ∀ H : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ X H →
                  (∀ y ∈ s, |H y - (∫ z, ℓ y z ∂P)| < η) → ∀ y ∈ K, a < H y := by
              clear * - hboundaryX
              intro K hK hKX a ha
              have hchoose : ∀ x : K, ∃ s : Finset (EuclideanSpace ℝ (Fin d)), (↑s : Set _) ⊆ X ∧
                  ∃ η : ℝ, 0 < η ∧ ∃ U : Set (EuclideanSpace ℝ (Fin d)), U ∈ 𝓝 (x : EuclideanSpace ℝ (Fin d)) ∧
                    ∀ H : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ X H →
                    (∀ y ∈ s, |H y - (∫ z, ℓ y z ∂P)| < η) →
                    ∀ y ∈ U ∩ X, a < H y := by
                intro x
                obtain ⟨s, hs, η, hη, U, hU, hcontrol⟩ :=
                  hboundaryX x (hKX x.2) (((∫ z, ℓ x z ∂P) - a) / 2) (by linarith [ha x x.2])
                refine ⟨s, hs, η, hη, U, hU, ?_⟩
                intro H hH hc y hy
                have hh := hcontrol H hH hc y hy
                linarith [ha x x.2]
              choose s hs η hη U hU hcontrol using hchoose
              obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => U ⟨x, hx⟩) (fun x hx => hU ⟨x, hx⟩)
              have hmin : ∀ t : Finset K, ∃ η' : ℝ, 0 < η' ∧ ∀ i ∈ t, η' ≤ η i := by
                intro t
                induction t using Finset.induction_on with
                | empty => exact ⟨1, by norm_num, by simp⟩
                | @insert i t hi ih =>
                  obtain ⟨η', hη', hh⟩ := ih
                  refine ⟨min (η i) η', lt_min (hη i) hη', ?_⟩
                  intro j hj
                  rcases Finset.mem_insert.mp hj with rfl | hj
                  · exact min_le_left _ _
                  · exact (min_le_right _ _).trans (hh j hj)
              obtain ⟨η', hη', hηt⟩ := hmin t
              refine ⟨t.biUnion s, ?_, η', hη', ?_⟩
              · intro y hy
                rcases Finset.mem_biUnion.mp hy with ⟨i, hi, hy⟩
                exact hs i hy
              · intro H hH hc y hy
                obtain ⟨i, hi, hyU⟩ := Set.mem_iUnion₂.mp (ht hy)
                apply hcontrol i H hH ?_ y ⟨hyU, hKX hy⟩
                intro z hz
                exact (hc z (Finset.mem_biUnion.mpr ⟨i, hi, hz⟩)).trans_le (hηt i hi)
            have hRexists : ∃ R : ℝ, 0 < R ∧ ∀ y ∈ X, dist y xstar = R →
                (∫ z, ℓ xstar z ∂P) + 2 ≤ ∫ z, ℓ y z ∂P := by
              clear * - hC
              rcases hC.2 with hK | hcoercive
              · obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall xstar
                refine ⟨max r 0 + 1, by positivity, ?_⟩
                intro y hy hyeq
                have hh := hr hy
                have hdist : dist y xstar ≤ r := hh
                have hge : r ≤ max r 0 := le_max_left _ _
                linarith
              · obtain ⟨r, hr⟩ := hcoercive ((∫ z, ℓ xstar z ∂P) + 2)
                refine ⟨max r 0 + ‖xstar‖ + 1, by positivity, ?_⟩
                intro y hy hyeq
                apply hr y hy
                have hh : dist y xstar ≤ ‖y‖ + ‖xstar‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
                have hge : r ≤ max r 0 := le_max_left _ _
                linarith
            obtain ⟨R, hRpos, hRsphere⟩ := hRexists
            let K := X ∩ Metric.closedBall xstar R
            have hKcompact : IsCompact K := (isCompact_closedBall xstar R).inter_left hclosed
            have hxstarK : xstar ∈ K := ⟨hxstar, by simp [hRpos.le]⟩
            let B := X ∩ Metric.sphere xstar R
            have hBcompact : IsCompact B := (isCompact_sphere xstar R).inter_left hclosed
            obtain ⟨sB, hsBX, ηB, hηB, hBcontrol⟩ := hcompactcontrol B hBcompact Set.inter_subset_left
              ((∫ z, ℓ xstar z ∂P) + 1) (by
                intro y hy
                have hh := hRsphere y hy.1 hy.2
                linarith)
            have houtside : ∀ H : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ X H →
                (∀ y ∈ sB, |H y - (∫ z, ℓ y z ∂P)| < ηB) →
                H xstar < (∫ z, ℓ xstar z ∂P) + 1 →
                ∀ y ∈ X, R ≤ dist y xstar → H xstar < H y := by
              clear * - hBcontrol hD hRpos hxstar
              intro H hH hclose hstarup y hy hyR
              let t := R / dist y xstar
              have hd : 0 < dist y xstar := hRpos.trans_le hyR
              have ht : 0 < t := div_pos hRpos hd
              have ht1 : t ≤ 1 := (div_le_one hd).mpr hyR
              let z := (1 - t) • xstar + t • y
              have hzX : z ∈ X := hD.1 hxstar hy (sub_nonneg.mpr ht1) ht.le (by ring)
              have hzd : dist z xstar = R := by
                have heq : z - xstar = t • (y - xstar) := by dsimp [z]; module
                rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm]
                dsimp [t]
                exact div_mul_cancel₀ R (ne_of_gt hd)
              have hzB : z ∈ B := ⟨hzX, hzd⟩
              have hzhigh := hBcontrol H hH hclose z hzB
              have hzc := hH.2 hxstar hy (sub_nonneg.mpr ht1) ht.le (by ring)
              change H z ≤ (1 - t) * H xstar + t * H y at hzc
              nlinarith
            have hvaluetest : ∀ δ : ℝ, 0 < δ →
                ∃ s : Finset (EuclideanSpace ℝ (Fin d)), (↑s : Set _) ⊆ X ∧
                ∃ η : ℝ, 0 < η ∧
                  ∀ H : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ X H →
                  (∀ y ∈ s, |H y - (∫ z, ℓ y z ∂P)| < η) →
                  (((∫ z, ℓ xstar z ∂P) - δ : ℝ) : EReal) ≤ (⨅ x : X, (H x : EReal)) ∧
                  (⨅ x : X, (H x : EReal)) ≤ (((∫ z, ℓ xstar z ∂P) + δ : ℝ) : EReal) := by
              clear * - hcompactcontrol hKcompact hstar houtside hsBX hηB hxstar
              intro δ hδ
              obtain ⟨sL, hsLX, ηL, hηL, hLcontrol⟩ := hcompactcontrol K hKcompact Set.inter_subset_left
                ((∫ z, ℓ xstar z ∂P) - δ) (fun y hy => by have hh := hstar y hy.1; linarith)
              let s := insert xstar (sB ∪ sL)
              let η := min ηB (min ηL (min δ 1))
              have hη : 0 < η := lt_min hηB (lt_min hηL (lt_min hδ (by norm_num)))
              refine ⟨s, ?_, η, hη, ?_⟩
              · intro y hy
                simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hy
                rcases hy with rfl | hy | hy
                · exact hxstar
                · exact hsBX hy
                · exact hsLX hy
              · intro H hH hc
                have hcloseB : ∀ y ∈ sB, |H y - (∫ z, ℓ y z ∂P)| < ηB := by
                  intro y hy
                  exact (hc y (by simp [s, hy])).trans_le (min_le_left _ _)
                have hcloseL : ∀ y ∈ sL, |H y - (∫ z, ℓ y z ∂P)| < ηL := by
                  intro y hy
                  exact (hc y (by simp [s, hy])).trans_le ((min_le_right _ _).trans (min_le_left _ _))
                have hcstar := abs_lt.mp (hc xstar (by simp [s]))
                have hηδ : η ≤ δ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
                have hη1 : η ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
                have hstarup : H xstar < (∫ z, ℓ xstar z ∂P) + 1 := by linarith [hcstar.2]
                constructor
                · apply le_iInf
                  intro y
                  apply EReal.coe_le_coe_iff.mpr
                  by_cases hyK : (y : EuclideanSpace ℝ (Fin d)) ∈ K
                  · exact (hLcontrol H hH hcloseL y hyK).le
                  · have hyR : R ≤ dist (y : EuclideanSpace ℝ (Fin d)) xstar := by
                      have hn : ¬ dist (y : EuclideanSpace ℝ (Fin d)) xstar ≤ R := by
                        intro hh
                        exact hyK ⟨y.2, hh⟩
                      exact (lt_of_not_ge hn).le
                    have ho := houtside H hH hcloseB hstarup y y.2 hyR
                    linarith [hcstar.1]
                · apply iInf_le_of_le (⟨xstar, hxstar⟩ : X)
                  exact EReal.coe_le_coe_iff.mpr (by linarith [hcstar.2])
            have hsolutiontest : ∀ δ : ℝ, 0 < δ →
                ∃ s : Finset (EuclideanSpace ℝ (Fin d)), (↑s : Set _) ⊆ X ∧
                ∃ η : ℝ, 0 < η ∧
                  ∀ H : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ X H →
                  (∀ y ∈ s, |H y - (∫ z, ℓ y z ∂P)| < η) →
                  GenEmpLik.Consistency.inclDist (GenEmpLik.Consistency.argminSet X H)
                    (GenEmpLik.Consistency.argminSet X (fun x => ∫ z, ℓ x z ∂P)) ≤ ENNReal.ofReal δ := by
              clear * - hcompactcontrol hKcompact hstar houtside hsBX hηB hxstar hFlsc
              intro δ hδ
              let Astar := GenEmpLik.Consistency.argminSet X (fun x => ∫ z, ℓ x z ∂P)
              let D := K ∩ {x | ENNReal.ofReal δ ≤ Metric.infEDist x Astar}
              have hDcompact : IsCompact D := hKcompact.inter_right
                (isClosed_le continuous_const Metric.continuous_infEDist)
              have hDgap : ∀ x ∈ D, (∫ z, ℓ xstar z ∂P) < ∫ z, ℓ x z ∂P := by
                intro x hx
                have hle := hstar x hx.1.1
                by_contra hn
                have heq : (∫ z, ℓ x z ∂P) = ∫ z, ℓ xstar z ∂P := le_antisymm (le_of_not_gt hn) hle
                have hxA : x ∈ Astar := by
                  refine ⟨hx.1.1, ?_⟩
                  intro y hy
                  change (∫ z, ℓ x z ∂P) ≤ ∫ z, ℓ y z ∂P
                  rw [heq]
                  exact hstar y hy
                have hz := Metric.infEDist_zero_of_mem hxA
                have hh : ENNReal.ofReal δ ≤ Metric.infEDist x Astar := hx.2
                rw [hz] at hh
                exact not_le_of_gt (ENNReal.ofReal_pos.mpr hδ) hh
              have hgap : ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ D, (∫ z, ℓ xstar z ∂P) + γ < ∫ z, ℓ x z ∂P := by
                rcases Set.eq_empty_or_nonempty D with hDe | hDne
                · exact ⟨1, by norm_num, by simp [hDe]⟩
                · obtain ⟨x, hx, hxmin⟩ := (hFlsc.mono (fun y hy => hy.1.1)).exists_isMinOn hDne hDcompact
                  refine ⟨((∫ z, ℓ x z ∂P) - (∫ z, ℓ xstar z ∂P)) / 2, by linarith [hDgap x hx], ?_⟩
                  intro y hy
                  have hh : (∫ z, ℓ x z ∂P) ≤ ∫ z, ℓ y z ∂P := hxmin hy
                  linarith [hDgap x hx]
              obtain ⟨γ, hγ, hgap⟩ := hgap
              obtain ⟨sD, hsDX, ηD, hηD, hDcontrol⟩ := hcompactcontrol D hDcompact (fun x hx => hx.1.1)
                ((∫ z, ℓ xstar z ∂P) + γ) hgap
              let s := insert xstar (sB ∪ sD)
              let η := min ηB (min ηD (min γ 1))
              have hη : 0 < η := lt_min hηB (lt_min hηD (lt_min hγ (by norm_num)))
              refine ⟨s, ?_, η, hη, ?_⟩
              · intro y hy
                simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hy
                rcases hy with rfl | hy | hy
                · exact hxstar
                · exact hsBX hy
                · exact hsDX hy
              · intro H hH hc
                have hcloseB : ∀ y ∈ sB, |H y - (∫ z, ℓ y z ∂P)| < ηB := by
                  intro y hy
                  exact (hc y (by simp [s, hy])).trans_le (min_le_left _ _)
                have hcloseD : ∀ y ∈ sD, |H y - (∫ z, ℓ y z ∂P)| < ηD := by
                  intro y hy
                  exact (hc y (by simp [s, hy])).trans_le ((min_le_right _ _).trans (min_le_left _ _))
                have hcstar := (abs_lt.mp (hc xstar (by simp [s]))).2
                have hηγ : η ≤ γ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
                have hη1 : η ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
                have hstarup : H xstar < (∫ z, ℓ xstar z ∂P) + 1 := by linarith
                unfold GenEmpLik.Consistency.inclDist
                apply iSup_le
                intro y
                apply iSup_le
                intro hy
                have hyK : y ∈ K := by
                  refine ⟨hy.1, ?_⟩
                  by_contra hn
                  have ho := houtside H hH hcloseB hstarup y hy.1 (lt_of_not_ge hn).le
                  exact not_le_of_gt ho (hy.2 xstar hxstar)
                apply le_of_lt
                by_contra hn
                have hyD : y ∈ D := ⟨hyK, le_of_not_gt hn⟩
                have hd := hDcontrol H hH hcloseD y hyD
                have hm := hy.2 xstar hxstar
                linarith
            constructor
            · intro δ hδ
              obtain ⟨s, hs, η, hη, htest⟩ := hvaluetest δ hδ
              have hfin := hfiniteprob s hs η hη
              apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfin
                (Filter.Eventually.of_forall fun n => bot_le) ?_
              filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
              apply measure_mono_ae
              filter_upwards [hrobconv] with ω hω
              intro hbad
              by_contra hnot
              have hclose : ∀ y ∈ s,
                  |robustRisk ℓ f ρ (fun i : Fin n => ξ i ω) y - (∫ z, ℓ y z ∂P)| < η := by
                intro y hy
                exact lt_of_not_ge (fun hh => hnot ⟨y, hy, hh⟩)
              have hb := htest (robustRisk ℓ f ρ (fun i : Fin n => ξ i ω)) (hω n hn) hclose
              change robustValue X ℓ f ρ (fun i : Fin n => ξ i ω) <
                  ((GenEmpLik.Coverage.optimalValue X ℓ P - δ : ℝ) : EReal) ∨
                  ((GenEmpLik.Coverage.optimalValue X ℓ P + δ : ℝ) : EReal) <
                    robustValue X ℓ f ρ (fun i : Fin n => ξ i ω) at hbad
              rw [hopt] at hbad
              rcases hbad with hlo | hhi
              · exact not_lt_of_ge hb.1 hlo
              · exact not_lt_of_ge hb.2 hhi
            · intro δ hδ
              obtain ⟨s, hs, η, hη, htest⟩ := hsolutiontest δ hδ
              have hfin := hfiniteprob s hs η hη
              apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfin
                (Filter.Eventually.of_forall fun n => bot_le) ?_
              filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
              apply measure_mono_ae
              filter_upwards [hrobconv] with ω hω
              intro hbad
              by_contra hnot
              have hclose : ∀ y ∈ s,
                  |robustRisk ℓ f ρ (fun i : Fin n => ξ i ω) y - (∫ z, ℓ y z ∂P)| < η := by
                intro y hy
                exact lt_of_not_ge (fun hh => hnot ⟨y, hy, hh⟩)
              have hb := htest (robustRisk ℓ f ρ (fun i : Fin n => ξ i ω)) (hω n hn) hclose
              exact not_lt_of_ge hb hbad
