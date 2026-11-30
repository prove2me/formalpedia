-- Prove2me | solution 1 for CoVaRMC.Batching.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:31:22.643904+00:00
-- url     : https://prove2.me/submissions/9d752fb8-0258-4585-82e4-4e92bc96b00d

import Mathlib
import Definitions.hex_16.hex_8c.Def_CoVaRMC_Batching_Setting
import Definitions.hex_36.hex_0a.Def_CoVaRMC_Batching_Supplement_Model

open MeasureTheory ProbabilityTheory Filter Topology

open CoVaRMC
open CoVaRMC.Batching
open CoVaRMC.Batching.Supplement

/-- Theorem 6, p. 21 (corrected: the never-satisfied moment hypothesis is dropped): under
Assumptions 1 and 2, with `n₁, n₂ ≥ 1` and `n₁ → ∞`, `n₂ → ∞`,
`Ỹ^IS → CoVaR_{α,β}` in probability. -/
theorem solution {d' : ℕ} (M : DeltaGamma d') (hγ : 0 < M.γ1d)
    (D : JointDensity) (Fc : ℝ → ℝ → ℝ) (α β : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (v c : ℝ) (𝒳 𝒴 : Set ℝ) (hFc : IsCondCDFVersion D Fc) (hA1 : Assumption1 D Fc v c 𝒳 𝒴)
    (hv : D.FX v = α) (hc : Fc c v = β) (hlaw : lawXY M = D.law) (hA2 : Assumption2 M 𝒴)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z1 : ℕ → Ω → (Fin d' → ℝ) × ℝ) (W2 : ℕ → Ω → Fin d' → ℝ) (hS : IsTwoStageSample P Z1 W2)
    (n1 n2 : ℕ → ℕ) (hn1 : ∀ ν, 0 < n1 ν) (hn2 : ∀ ν, 0 < n2 ν)
    (hn1t : Tendsto n1 atTop atTop) (hn2t : Tendsto n2 atTop atTop) :
    TendstoInMeasure P (fun ν ω => YIS M Z1 W2 α β (n1 ν) (n2 ν) ω) atTop (fun _ => c) := by
      suffices h5 : ∀ y ∈ 𝒴, TendstoInMeasure P
          (fun ν ω => Ftilde M W2 (n2 ν) y (vTilde M Z1 α (n1 ν) ω) ω) atTop (fun _ => Fc y v) by
        clear hlaw hA2 hS
        have hq1 : ∀ w x, 0 ≤ M.q1 w x := by
          intro w x; unfold DeltaGamma.q1; split_ifs
          · exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (by unfold DeltaGamma.lam; exact Real.sqrt_nonneg _)
          · exact le_rfl
        have hq2 : ∀ w x, 0 ≤ M.q2 w x := by
          intro w x; unfold DeltaGamma.q2; split_ifs
          · exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (by unfold DeltaGamma.lam; exact Real.sqrt_nonneg _)
          · exact le_rfl
        have hQy : ∀ w x y y', y ≤ y' → M.Qy y x w ≤ M.Qy y' x w := by
          intro w x y y' h; unfold DeltaGamma.Qy
          apply add_le_add
          · split_ifs with h1 h2 <;> first | exact le_rfl | exact hq1 _ _ | exact absurd (h1.trans h) h2
          · split_ifs with h1 h2 <;> first | exact le_rfl | exact hq2 _ _ | exact absurd (h1.trans h) h2
        have hmono : ∀ (n : ℕ) (x : ℝ) (ω : Ω) (y y' : ℝ), y ≤ y' →
            Ftilde M W2 n y x ω ≤ Ftilde M W2 n y' x ω := by
          intro n x ω y y' hyy
          unfold Ftilde
          apply div_le_div_of_nonneg_right _ (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun k _ => add_nonneg (hq1 _ _) (hq2 _ _)))
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hQy _ _ _ _ hyy)
            (inv_nonneg.2 (Nat.cast_nonneg _))
        obtain ⟨h𝒳o, hv𝒳, h𝒴o, hc𝒴, -, hfXpos, -, hfpos, -⟩ := hA1
        have hfXv : 0 < D.fX v := hfXpos v hv𝒳
        have hint : Integrable (fun t => D.f (v, t)) := by
          apply Integrable.of_integral_ne_zero
          exact hfXv.ne'
        have hFcv : ∀ y, Fc y v = (∫ t in Set.Iic y, D.f (v, t)) / D.fX v := fun y => hFc v hfXv y
        have hstrict : ∀ a b, a < b → Set.Icc a b ⊆ 𝒴 → Fc a v < Fc b v := by
          intro a b hab hsub
          rw [hFcv, hFcv]
          apply div_lt_div_of_pos_right _ hfXv
          have hd := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (a := a) (b := b)
            hint.integrableOn hint.integrableOn
          have hpos : 0 < ∫ t in a..b, D.f (v, t) := by
            apply intervalIntegral.intervalIntegral_pos_of_pos_on hint.intervalIntegrable _ hab
            intro t ht
            exact hfpos (v, t) ⟨hv𝒳, hsub ⟨ht.1.le, ht.2.le⟩⟩
          linarith only [hd, hpos]
        obtain ⟨ε0, hε0, hball⟩ := Metric.isOpen_iff.1 h𝒴o c hc𝒴
        rw [tendstoInMeasure_iff_dist]
        intro ε hε
        obtain ⟨e, he0, heε, heε0⟩ : ∃ e : ℝ, 0 < e ∧ e < ε ∧ e < ε0 :=
          ⟨min (ε / 2) (ε0 / 2), lt_min (half_pos hε) (half_pos hε0),
            lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε),
            lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε0)⟩
        have hsubU : Set.Icc c (c + e) ⊆ 𝒴 := fun t ht => hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith only [ht.1, ht.2, he0, heε0])
        have hsubL : Set.Icc (c - e) c ⊆ 𝒴 := fun t ht => hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith only [ht.1, ht.2, he0, heε0])
        have hU : β < Fc (c + e) v := hc ▸ hstrict c (c + e) (by linarith only [he0]) hsubU
        have hL : Fc (c - e) v < β := hc ▸ hstrict (c - e) c (by linarith only [he0]) hsubL
        obtain ⟨δ, hδ0, hδU, hδL⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ Fc (c + e) v - β ∧ δ ≤ β - Fc (c - e) v :=
          ⟨min (Fc (c + e) v - β) (β - Fc (c - e) v), lt_min (by linarith only [hU]) (by linarith only [hL]),
            min_le_left _ _, min_le_right _ _⟩
        have tU := tendstoInMeasure_iff_dist.1 (h5 (c + e) (hsubU ⟨by linarith only [he0], le_rfl⟩)) δ hδ0
        have tL := tendstoInMeasure_iff_dist.1 (h5 (c - e) (hsubL ⟨le_rfl, by linarith only [he0]⟩)) δ hδ0
        have tS := tU.add tL
        rw [add_zero] at tS
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tS (fun _ => zero_le) ?_
        intro ν
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro ω hω
        simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
        by_contra hcon
        push_neg at hcon
        obtain ⟨h1, h2⟩ := hcon
        rw [Real.dist_eq] at h1 h2 hω
        have hFU : β ≤ Ftilde M W2 (n2 ν) (c + e) (vTilde M Z1 α (n1 ν) ω) ω := by
          linarith only [(abs_lt.1 h1).1, hδU]
        have hFL : Ftilde M W2 (n2 ν) (c - e) (vTilde M Z1 α (n1 ν) ω) ω < β := by
          linarith only [(abs_lt.1 h2).2, hδL]
        have hmem : ∀ y ∈ {y : ℝ | β ≤ Ftilde M W2 (n2 ν) y (vTilde M Z1 α (n1 ν) ω) ω}, c - e < y := by
          intro y hy
          by_contra hle; push_neg at hle
          exact absurd (lt_of_le_of_lt (hmono _ _ _ _ _ hle) hFL) (not_lt.2 hy)
        have hbdd : BddBelow {y : ℝ | β ≤ Ftilde M W2 (n2 ν) y (vTilde M Z1 α (n1 ν) ω) ω} :=
          ⟨c - e, fun y hy => (hmem y hy).le⟩
        have hup : YIS M Z1 W2 α β (n1 ν) (n2 ν) ω ≤ c + e := csInf_le hbdd hFU
        have hlo : c - e ≤ YIS M Z1 W2 α β (n1 ν) (n2 ν) ω :=
          le_csInf ⟨c + e, hFU⟩ fun y hy => (hmem y hy).le
        have habs : |YIS M Z1 W2 α β (n1 ν) (n2 ν) ω - c| ≤ e :=
          abs_le.2 ⟨by linarith only [hlo], by linarith only [hup]⟩
        linarith only [habs, hω, heε]
      intro y hy
      have QREP : (∀ A, MeasurableSet A → ∀ y : ℝ, lawXY M (A ×ˢ Set.Iic y) = ∫⁻ x in A, ∫⁻ w, ENNReal.ofReal (M.Qy y x w) ∂(stdW d')) ∧
          (∀ A, MeasurableSet A → lawXY M (A ×ˢ Set.univ) = ∫⁻ x in A, ∫⁻ w, ENNReal.ofReal (M.Qx x w) ∂(stdW d')) := by
        classical
        have key : ∀ (w : Fin d' → ℝ) (A B : Set ℝ), MeasurableSet A → MeasurableSet B →
            gaussianReal 0 1 {z | M.X w z ∈ A ∧ M.Y w z ∈ B} =
              (∫⁻ x in A, ENNReal.ofReal (if M.Y1 w x ∈ B then M.q1 w x else 0)) +
              ∫⁻ x in A, ENNReal.ofReal (if M.Y2 w x ∈ B then M.q2 w x else 0) := by
          intro w A B hA hB
          set m : ℝ := -M.δ1d / (2 * M.γ1d) with hm
          have hXc : Continuous (fun z => M.X w z) := by unfold DeltaGamma.X; fun_prop
          have hYc : Continuous (fun z => M.Y w z) := by unfold DeltaGamma.Y; fun_prop
          have hSm : MeasurableSet {z | M.X w z ∈ A ∧ M.Y w z ∈ B} :=
            (hXc.measurable hA).inter (hYc.measurable hB)
          set S := {z | M.X w z ∈ A ∧ M.Y w z ∈ B} with hSdef
          have h2γ : 0 < 2 * M.γ1d := by positivity
          have hpos2 : ∀ z, m < z → 0 < M.δ1d + 2 * M.γ1d * z := by
            intro z hz; rw [hm, div_lt_iff₀ h2γ] at hz; linarith
          have hneg1 : ∀ z, z < m → M.δ1d + 2 * M.γ1d * z < 0 := by
            intro z hz; rw [hm, lt_div_iff₀ h2γ] at hz; linarith
          have hlamX : ∀ z, M.lam w (M.X w z) = |M.δ1d + 2 * M.γ1d * z| := by
            intro z; unfold DeltaGamma.lam DeltaGamma.X
            rw [← Real.sqrt_sq_eq_abs]; congr 1; ring
          have hgX : ∀ z, z ≠ m → M.gStar w < M.X w z := by
            intro z hz; unfold DeltaGamma.gStar DeltaGamma.X
            have hne : M.δ1d + 2 * M.γ1d * z ≠ 0 := by
              intro h; apply hz; rw [hm]; field_simp; linarith
            have e : M.xi1 w + M.δ1d * z + M.γ1d * z ^ 2 - (M.xi1 w - M.δ1d ^ 2 / (4 * M.γ1d))
                = (M.δ1d + 2 * M.γ1d * z) ^ 2 / (4 * M.γ1d) := by field_simp; ring
            have : 0 < (M.δ1d + 2 * M.γ1d * z) ^ 2 / (4 * M.γ1d) := by positivity
            linarith
          have hr2X : ∀ z, m < z → M.r2 w (M.X w z) = z := by
            intro z hz; unfold DeltaGamma.r2; rw [hlamX, abs_of_pos (hpos2 z hz)]; field_simp; ring
          have hr1X : ∀ z, z < m → M.r1 w (M.X w z) = z := by
            intro z hz; unfold DeltaGamma.r1; rw [hlamX, abs_of_neg (hneg1 z hz)]; field_simp; ring
          -- roots of g(z) = x for x > g*
          have hroot : ∀ x, M.gStar w < x → 0 < M.lam w x ∧
              M.X w (M.r1 w x) = x ∧ M.X w (M.r2 w x) = x := by
            intro x hx
            unfold DeltaGamma.gStar at hx
            have hD : 0 < M.δ1d ^ 2 + 4 * M.γ1d * (x - M.xi1 w) := by
              have : M.δ1d ^ 2 / (4 * M.γ1d) * (4 * M.γ1d) = M.δ1d ^ 2 := by field_simp
              nlinarith
            have hs : 0 < M.lam w x := by unfold DeltaGamma.lam; exact Real.sqrt_pos.2 hD
            have hs2 : M.lam w x ^ 2 = M.δ1d ^ 2 + 4 * M.γ1d * (x - M.xi1 w) := by
              unfold DeltaGamma.lam; exact Real.sq_sqrt hD.le
            refine ⟨hs, ?_, ?_⟩
            · unfold DeltaGamma.X DeltaGamma.r1
              have e : M.xi1 w + M.δ1d * ((-M.δ1d - M.lam w x) / (2 * M.γ1d)) +
                  M.γ1d * ((-M.δ1d - M.lam w x) / (2 * M.γ1d)) ^ 2
                  = M.xi1 w + (M.lam w x ^ 2 - M.δ1d ^ 2) / (4 * M.γ1d) := by field_simp; ring
              rw [e, hs2]; field_simp; ring
            · unfold DeltaGamma.X DeltaGamma.r2
              have e : M.xi1 w + M.δ1d * ((-M.δ1d + M.lam w x) / (2 * M.γ1d)) +
                  M.γ1d * ((-M.δ1d + M.lam w x) / (2 * M.γ1d)) ^ 2
                  = M.xi1 w + (M.lam w x ^ 2 - M.δ1d ^ 2) / (4 * M.γ1d) := by field_simp; ring
              rw [e, hs2]; field_simp; ring
          have himg2 : (fun z => M.X w z) '' Set.Ioi m = Set.Ioi (M.gStar w) := by
            ext x; constructor
            · rintro ⟨z, hz, rfl⟩; exact hgX z (ne_of_gt hz)
            · intro hx
              obtain ⟨hs, -, h2⟩ := hroot x hx
              refine ⟨M.r2 w x, ?_, h2⟩
              show m < M.r2 w x
              unfold DeltaGamma.r2; rw [hm]
              exact div_lt_div_of_pos_right (by linarith) h2γ
          have himg1 : (fun z => M.X w z) '' Set.Iio m = Set.Ioi (M.gStar w) := by
            ext x; constructor
            · rintro ⟨z, hz, rfl⟩; exact hgX z (ne_of_lt hz)
            · intro hx
              obtain ⟨hs, h1, -⟩ := hroot x hx
              refine ⟨M.r1 w x, ?_, h1⟩
              show M.r1 w x < m
              unfold DeltaGamma.r1; rw [hm]
              exact div_lt_div_of_pos_right (by linarith) h2γ
          have hd : ∀ z, HasDerivAt (fun z => M.X w z) (M.δ1d + 2 * M.γ1d * z) z := by
            intro z
            have h1 := ((hasDerivAt_id z).const_mul M.δ1d).const_add (M.xi1 w)
            have h2 := (hasDerivAt_pow 2 z).const_mul M.γ1d
            have h := h1.add h2
            have e1 : ((fun x => M.xi1 w + M.δ1d * id x) + fun y => M.γ1d * y ^ 2) = fun z => M.X w z := by
              funext t; simp [DeltaGamma.X]
            rw [e1] at h
            exact h.congr_deriv (by push_cast; ring)
          have hinj2 : Set.InjOn (fun z => M.X w z) (Set.Ioi m) := by
            intro a ha b hb hab
            rw [← hr2X a ha, ← hr2X b hb]; simp only at hab; rw [hab]
          have hinj1 : Set.InjOn (fun z => M.X w z) (Set.Iio m) := by
            intro a ha b hb hab
            rw [← hr1X a ha, ← hr1X b hb]; simp only at hab; rw [hab]
          have hq1m : Measurable (fun x => M.q1 w x) := by
            unfold DeltaGamma.q1 DeltaGamma.r1 DeltaGamma.lam DeltaGamma.gStar
            exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
              (((measurable_gaussianPDFReal 0 1).comp (by fun_prop)).div (by fun_prop)) measurable_const
          have hq2m : Measurable (fun x => M.q2 w x) := by
            unfold DeltaGamma.q2 DeltaGamma.r2 DeltaGamma.lam DeltaGamma.gStar
            exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
              (((measurable_gaussianPDFReal 0 1).comp (by fun_prop)).div (by fun_prop)) measurable_const
          have hY1m : Measurable (fun x => M.Y1 w x) := by
            unfold DeltaGamma.Y1 DeltaGamma.r1 DeltaGamma.lam; fun_prop
          have hY2m : Measurable (fun x => M.Y2 w x) := by
            unfold DeltaGamma.Y2 DeltaGamma.r2 DeltaGamma.lam; fun_prop
          -- branch 2
          have hb2 : ∫⁻ x in A, ENNReal.ofReal (if M.Y2 w x ∈ B then M.q2 w x else 0)
              = ∫⁻ z in Set.Ioi m, S.indicator (gaussianPDF 0 1) z := by
            rw [← lintegral_indicator hA]
            rw [← setLIntegral_eq_of_support_subset (s := Set.Ioi (M.gStar w))]
            · rw [← himg2, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
                (fun z _ => (hd z).hasDerivWithinAt) hinj2]
              refine setLIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)
              have hz' : m < z := hz
              have hq : M.q2 w (M.X w z) = gaussianPDFReal 0 1 z / |M.δ1d + 2 * M.γ1d * z| := by
                unfold DeltaGamma.q2; rw [if_pos (hgX z (ne_of_gt hz')), hr2X z hz', hlamX]
              have hY : M.Y2 w (M.X w z) = M.Y w z := by
                unfold DeltaGamma.Y2 DeltaGamma.Y; rw [hr2X z hz']
              have hc : 0 < |M.δ1d + 2 * M.γ1d * z| := abs_pos.2 (hpos2 z hz').ne'
              by_cases hXA : M.X w z ∈ A <;> by_cases hYB : M.Y w z ∈ B <;>
                simp [Set.indicator, hSdef, hXA, hYB, hq, hY, gaussianPDF]
              rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_div_cancel₀ _ hc.ne']
            · intro x hx
              by_contra hx'
              apply hx
              have : ¬ M.gStar w < x := hx'
              simp [Set.indicator, DeltaGamma.q2, this]
          have hb1 : ∫⁻ x in A, ENNReal.ofReal (if M.Y1 w x ∈ B then M.q1 w x else 0)
              = ∫⁻ z in Set.Iio m, S.indicator (gaussianPDF 0 1) z := by
            rw [← lintegral_indicator hA]
            rw [← setLIntegral_eq_of_support_subset (s := Set.Ioi (M.gStar w))]
            · rw [← himg1, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Iio
                (fun z _ => (hd z).hasDerivWithinAt) hinj1]
              refine setLIntegral_congr_fun measurableSet_Iio (fun z hz => ?_)
              have hz' : z < m := hz
              have hq : M.q1 w (M.X w z) = gaussianPDFReal 0 1 z / |M.δ1d + 2 * M.γ1d * z| := by
                unfold DeltaGamma.q1; rw [if_pos (hgX z (ne_of_lt hz')), hr1X z hz', hlamX]
              have hY : M.Y1 w (M.X w z) = M.Y w z := by
                unfold DeltaGamma.Y1 DeltaGamma.Y; rw [hr1X z hz']
              have hc : 0 < |M.δ1d + 2 * M.γ1d * z| := abs_pos.2 (hneg1 z hz').ne
              by_cases hXA : M.X w z ∈ A <;> by_cases hYB : M.Y w z ∈ B <;>
                simp [Set.indicator, hSdef, hXA, hYB, hq, hY, gaussianPDF]
              rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_div_cancel₀ _ hc.ne']
            · intro x hx
              by_contra hx'
              apply hx
              have : ¬ M.gStar w < x := hx'
              simp [Set.indicator, DeltaGamma.q1, this]
          rw [hb1, hb2, gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ hSm,
            ← lintegral_indicator hSm]
          conv_lhs => rw [← restrict_compl_singleton (μ := (volume : Measure ℝ)) m,
            ← Set.Iio_union_Ioi]
          exact lintegral_union measurableSet_Ioi (Set.disjoint_left.2 (fun a (h1 : a < m) (h2 : m < a) => lt_asymm h1 h2))
        have hq1 : ∀ w x, 0 ≤ M.q1 w x := by
          intro w x
          unfold DeltaGamma.q1 DeltaGamma.lam
          split_ifs
          · exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.sqrt_nonneg _)
          · exact le_rfl
        have hq2 : ∀ w x, 0 ≤ M.q2 w x := by
          intro w x
          unfold DeltaGamma.q2 DeltaGamma.lam
          split_ifs
          · exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.sqrt_nonneg _)
          · exact le_rfl
        have hJq1 : Measurable (fun p : (Fin d' → ℝ) × ℝ => M.q1 p.1 p.2) := by
          unfold DeltaGamma.q1 DeltaGamma.r1 DeltaGamma.lam DeltaGamma.gStar DeltaGamma.xi1
          exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
            (((measurable_gaussianPDFReal 0 1).comp (by fun_prop)).div (by fun_prop)) measurable_const
        have hJq2 : Measurable (fun p : (Fin d' → ℝ) × ℝ => M.q2 p.1 p.2) := by
          unfold DeltaGamma.q2 DeltaGamma.r2 DeltaGamma.lam DeltaGamma.gStar DeltaGamma.xi1
          exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
            (((measurable_gaussianPDFReal 0 1).comp (by fun_prop)).div (by fun_prop)) measurable_const
        have hJY1 : Measurable (fun p : (Fin d' → ℝ) × ℝ => M.Y1 p.1 p.2) := by
          unfold DeltaGamma.Y1 DeltaGamma.r1 DeltaGamma.lam DeltaGamma.xi1 DeltaGamma.eta; fun_prop
        have hJY2 : Measurable (fun p : (Fin d' → ℝ) × ℝ => M.Y2 p.1 p.2) := by
          unfold DeltaGamma.Y2 DeltaGamma.r2 DeltaGamma.lam DeltaGamma.xi1 DeltaGamma.eta; fun_prop
        have hXYm : Measurable (fun p : (Fin d' → ℝ) × ℝ => (M.X p.1 p.2, M.Y p.1 p.2)) := by
          unfold DeltaGamma.X DeltaGamma.Y DeltaGamma.xi1 DeltaGamma.eta; fun_prop
        have : IsProbabilityMeasure (stdW d') := by unfold stdW; infer_instance
        have gen : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
            lawXY M (A ×ˢ B) = ∫⁻ x in A, ∫⁻ w,
              (ENNReal.ofReal (if M.Y1 w x ∈ B then M.q1 w x else 0) +
                ENNReal.ofReal (if M.Y2 w x ∈ B then M.q2 w x else 0)) ∂(stdW d') := by
          intro A B hA hB
          have hm1 : Measurable (fun p : (Fin d' → ℝ) × ℝ =>
              ENNReal.ofReal (if M.Y1 p.1 p.2 ∈ B then M.q1 p.1 p.2 else 0)) :=
            ENNReal.measurable_ofReal.comp (Measurable.ite (hJY1 hB) hJq1 measurable_const)
          have hm2 : Measurable (fun p : (Fin d' → ℝ) × ℝ =>
              ENNReal.ofReal (if M.Y2 p.1 p.2 ∈ B then M.q2 p.1 p.2 else 0)) :=
            ENNReal.measurable_ofReal.comp (Measurable.ite (hJY2 hB) hJq2 measurable_const)
          unfold lawXY lawZ
          rw [Measure.map_apply hXYm (hA.prod hB), Measure.prod_apply (hXYm (hA.prod hB))]
          rw [← lintegral_lintegral_swap ((hm1.add hm2).aemeasurable)]
          refine lintegral_congr (fun w => ?_)
          have hmw : Measurable (fun x => ENNReal.ofReal (if M.Y1 w x ∈ B then M.q1 w x else 0)) := by
            have h1 : Measurable (fun x => M.Y1 w x) := by
              unfold DeltaGamma.Y1 DeltaGamma.r1 DeltaGamma.lam; fun_prop
            have h2 : Measurable (fun x => M.q1 w x) := by
              unfold DeltaGamma.q1 DeltaGamma.r1 DeltaGamma.lam DeltaGamma.gStar
              exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
                (((measurable_gaussianPDFReal 0 1).comp (by fun_prop)).div (by fun_prop)) measurable_const
            exact ENNReal.measurable_ofReal.comp (Measurable.ite (h1 hB) h2 measurable_const)
          rw [lintegral_add_left hmw, ← key w A B hA hB]
          congr 1
        refine ⟨fun A hA y => ?_, fun A hA => ?_⟩
        · rw [gen A (Set.Iic y) hA measurableSet_Iic]
          refine lintegral_congr (fun x => lintegral_congr (fun w => ?_))
          rw [← ENNReal.ofReal_add (by split_ifs <;> simp [hq1]) (by split_ifs <;> simp [hq2])]
          unfold DeltaGamma.Qy
          simp only [Set.mem_Iic]
        · rw [gen A Set.univ hA MeasurableSet.univ]
          refine lintegral_congr (fun x => lintegral_congr (fun w => ?_))
          rw [← ENNReal.ofReal_add (by split_ifs <;> simp [hq1]) (by split_ifs <;> simp [hq2])]
          unfold DeltaGamma.Qx
          simp only [Set.mem_univ, if_true]

      obtain ⟨hQy, hQx⟩ := QREP
      have IDENT : 0 < EQ M v ∧ EQy M y v / EQ M v = Fc y v := by
        obtain ⟨hXo, hvX, -, -, hfXc, hfXpos, -, -, hFcd⟩ := hA1
        obtain ⟨hQxi, hQyi, hEQd, -, hEQyd⟩ := hA2
        have hq1 : ∀ w x, 0 ≤ M.q1 w x := by
          intro w x
          unfold DeltaGamma.q1 DeltaGamma.lam
          split_ifs
          · exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.sqrt_nonneg _)
          · exact le_rfl
        have hq2 : ∀ w x, 0 ≤ M.q2 w x := by
          intro w x
          unfold DeltaGamma.q2 DeltaGamma.lam
          split_ifs
          · exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.sqrt_nonneg _)
          · exact le_rfl
        have hQy0 : ∀ x w, 0 ≤ M.Qy y x w := by
          intro x w
          unfold DeltaGamma.Qy
          refine add_nonneg ?_ ?_
          · split_ifs
            · exact hq1 w x
            · exact le_rfl
          · split_ifs
            · exact hq2 w x
            · exact le_rfl
        have hQx0 : ∀ x w, 0 ≤ M.Qx x w := fun x w => add_nonneg (hq1 w x) (hq2 w x)
        have hF : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (D.f p)) :=
          ENNReal.measurable_ofReal.comp D.measurable
        have hlawAB : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
            D.law (A ×ˢ B) = ∫⁻ x in A, ∫⁻ t in B, ENNReal.ofReal (D.f (x, t)) := by
          intro A B hA hB
          unfold JointDensity.law
          rw [withDensity_apply _ (hA.prod hB), Measure.volume_eq_prod, ← Measure.prod_restrict,
            lintegral_prod _ hF.aemeasurable]
        have key : ∀ (g : ℝ → ℝ) (B : Set ℝ), MeasurableSet B → Continuous g → (∀ x, 0 ≤ g x) →
            (∀ A, MeasurableSet A → lawXY M (A ×ˢ B) = ∫⁻ x in A, ENNReal.ofReal (g x)) →
            ∀ h : ℝ → ℝ, ContinuousOn h 𝒳 → (∀ x ∈ 𝒳, 0 ≤ h x) →
            (∀ x ∈ 𝒳, ∫⁻ t in B, ENNReal.ofReal (D.f (x, t)) = ENNReal.ofReal (h x)) → g v = h v := by
          intro g B hB hg hg0 hgl h hh hh0 hhl
          have hm2 : Measurable (fun x => ∫⁻ t in B, ENNReal.ofReal (D.f (x, t))) :=
            Measurable.lintegral_prod_right' hF
          have hae : (fun x => ENNReal.ofReal (g x)) =ᵐ[volume]
              (fun x => ∫⁻ t in B, ENNReal.ofReal (D.f (x, t))) :=
            ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (ENNReal.measurable_ofReal.comp hg.measurable)
              hm2 (fun A hA _ => by rw [← hgl A hA, hlaw, hlawAB A B hA hB])
          have hae2 : (fun x => ENNReal.ofReal (g x)) =ᵐ[volume.restrict 𝒳]
              (fun x => ENNReal.ofReal (h x)) := by
            have := ae_restrict_of_ae (s := 𝒳) hae
            filter_upwards [this, ae_restrict_mem hXo.measurableSet] with x hx hxX
            rw [hx, hhl x hxX]
          have := Measure.eqOn_open_of_ae_eq hae2 hXo
            (ENNReal.continuous_ofReal.comp hg).continuousOn
            (ENNReal.continuous_ofReal.comp_continuousOn hh) hvX
          exact (ENNReal.ofReal_eq_ofReal_iff (hg0 v) (hh0 v hvX)).1 this
        have hint : ∀ x ∈ 𝒳, Integrable (fun t => D.f (x, t)) := by
          intro x hx
          by_contra hni
          have h0 : D.fX x = 0 := by unfold JointDensity.fX; exact integral_undef hni
          have := hfXpos x hx
          linarith
        have hEQ : EQ M v = D.fX v := by
          refine key (EQ M) Set.univ MeasurableSet.univ hEQd.continuous
            (fun x => integral_nonneg (hQx0 x)) ?_ D.fX hfXc.continuousOn
            (fun x hx => (hfXpos x hx).le) ?_
          · intro A hA
            refine (hQx A hA).trans (lintegral_congr fun x => ?_)
            exact (ofReal_integral_eq_lintegral_ofReal (hQxi x) (ae_of_all _ (hQx0 x))).symm
          · intro x hx
            rw [Measure.restrict_univ]
            exact (ofReal_integral_eq_lintegral_ofReal (hint x hx)
              (ae_of_all _ (fun t => D.nonneg _))).symm
        have hIic : ∀ x ∈ 𝒳, (∫ t in Set.Iic y, D.f (x, t)) = Fc y x * D.fX x := by
          intro x hx
          rw [hFc x (hfXpos x hx) y]
          unfold JointDensity.condCDF
          field_simp [(hfXpos x hx).ne']
        have hh0 : ∀ x ∈ 𝒳, 0 ≤ Fc y x * D.fX x := by
          intro x hx
          rw [← hIic x hx]
          exact setIntegral_nonneg measurableSet_Iic (fun t _ => D.nonneg _)
        have hEQy : EQy M y v = Fc y v * D.fX v := by
          refine key (EQy M y) (Set.Iic y) measurableSet_Iic (hEQyd y hy).1.continuous
            (fun x => integral_nonneg (hQy0 x)) ?_ (fun x => Fc y x * D.fX x)
            ((hFcd y hy).1.continuous.continuousOn.mul hfXc.continuousOn)
            hh0 ?_
          · intro A hA
            refine (hQy A hA y).trans (lintegral_congr fun x => ?_)
            exact (ofReal_integral_eq_lintegral_ofReal (hQyi y hy x) (ae_of_all _ (hQy0 x))).symm
          · intro x hx
            rw [← hIic x hx]
            exact (ofReal_integral_eq_lintegral_ofReal (hint x hx).integrableOn
              (ae_of_all _ (fun t => D.nonneg _))).symm
        have hpos : 0 < EQ M v := hEQ ▸ hfXpos v hvX
        refine ⟨hpos, ?_⟩
        rw [hEQy, hEQ]
        field_simp [(hfXpos v hvX).ne']
      have CONS : ∀ δ > 0, Tendsto (fun ν => P {ω | δ ≤ |vTilde M Z1 α (n1 ν) ω - v|}) atTop (𝓝 0) := by
        clear hQy hQx IDENT
        classical
        intro δ hδ
        obtain ⟨hα0, hα1⟩ := hα
        obtain ⟨h𝒳o, hv𝒳, -, -, -, hfXpos, -⟩ := hA1
        have hB4card : ∀ (N : ℕ) (x : Fin N → ℝ) (i : Fin N) (t : ℝ),
            ImpactInvesting.Portfolio.orderStat x i ≤ t ↔
              (i : ℕ) < (Finset.univ.filter (fun j => x j ≤ t)).card := by
          intro N x i t
          have hmono : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
          have hc : (Finset.univ.filter (fun j => x j ≤ t)).card =
              (Finset.univ.filter (fun m => x (Tuple.sort x m) ≤ t)).card := by
            apply Finset.card_equiv (Tuple.sort x).symm
            intro j; simp
          rw [hc]
          unfold ImpactInvesting.Portfolio.orderStat
          constructor
          · intro h
            have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun m => x (Tuple.sort x m) ≤ t) := by
              intro m hm
              simp only [Finset.mem_Iic] at hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact le_trans (hmono hm) h
            have := Finset.card_le_card hsub
            rw [Fin.card_Iic] at this
            omega
          · intro h
            by_contra hlt
            push Not at hlt
            have hsub : Finset.univ.filter (fun m => x (Tuple.sort x m) ≤ t) ⊆ Finset.Iio i := by
              intro m hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              simp only [Finset.mem_Iio]
              by_contra hmi
              push Not at hmi
              have := hmono hmi
              simp only [Function.comp] at this
              linarith
            have := Finset.card_le_card hsub
            rw [Fin.card_Iio] at this
            omega
        obtain ⟨Xs, hXs⟩ : ∃ Xs : ℕ → Ω → ℝ, Xs = fun i ω => M.X (Z1 i ω).1 (Z1 i ω).2 := ⟨_, rfl⟩
        have hB4X : Measurable (fun q : (Fin d' → ℝ) × ℝ => M.X q.1 q.2) := by
          apply Continuous.measurable
          unfold DeltaGamma.X DeltaGamma.xi1
          fun_prop
        have hXm2 : Measurable (fun q : ((Fin d' → ℝ) × ℝ) × (Fin d' → ℝ) => M.X q.1.1 q.1.2) :=
          hB4X.comp measurable_fst
        have hXsm : ∀ i, Measurable (Xs i) := fun i => by
          subst hXs
          have hZ : Measurable (Z1 i) := measurable_fst.comp (hS.1 i)
          exact hB4X.comp hZ
        have hmap : ∀ i, P.map (Xs i) = D.law.map Prod.fst := by
          intro i
          have h1 : Xs i = (fun q : ((Fin d' → ℝ) × ℝ) × (Fin d' → ℝ) => M.X q.1.1 q.1.2) ∘
              (fun ω => (Z1 i ω, W2 i ω)) := by rw [hXs]; rfl
          rw [h1, ← Measure.map_map hXm2 (hS.1 i), hS.2.2 i, ← hlaw]
          have h2 : (fun q : ((Fin d' → ℝ) × ℝ) × (Fin d' → ℝ) => M.X q.1.1 q.1.2) =
              (fun q : (Fin d' → ℝ) × ℝ => M.X q.1 q.2) ∘ Prod.fst := rfl
          have : IsProbabilityMeasure (stdW d') := by unfold stdW; infer_instance
          rw [h2, ← Measure.map_map hB4X measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
          unfold lawXY
          rw [Measure.map_map measurable_fst (by
            apply Continuous.measurable
            unfold DeltaGamma.X DeltaGamma.Y DeltaGamma.xi1 DeltaGamma.eta; fun_prop)]
          rfl
        have hfX0 : ∀ x, 0 ≤ D.fX x := fun x => integral_nonneg fun y => D.nonneg _
        have hint : Integrable D.f (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]; exact D.integrable
        have hfXint : Integrable D.fX := hint.integral_prod_left
        have hFX0 : ∀ t, 0 ≤ D.FX t := fun t => setIntegral_nonneg measurableSet_Iic fun x _ => hfX0 x
        have hlawIic : ∀ t, D.law (Set.Iic t ×ˢ Set.univ) = ENNReal.ofReal (D.FX t) := by
          intro t
          unfold JointDensity.law
          rw [withDensity_apply _ (measurableSet_Iic.prod MeasurableSet.univ), Measure.volume_eq_prod,
            ← Measure.prod_restrict, Measure.restrict_univ,
            lintegral_prod (fun p => ENNReal.ofReal (D.f p)) (ENNReal.measurable_ofReal.comp D.measurable).aemeasurable]
          unfold JointDensity.FX
          rw [ofReal_integral_eq_lintegral_ofReal hfXint.integrableOn (ae_of_all _ hfX0)]
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_of_ae hint.prod_right_ae] with x hx
          unfold JointDensity.fX
          rw [ofReal_integral_eq_lintegral_ofReal hx (ae_of_all _ fun y => D.nonneg _)]
        have hPX : ∀ i t, P.real {ω | Xs i ω ≤ t} = D.FX t := by
          intro i t
          have : P {ω | Xs i ω ≤ t} = D.law (Set.Iic t ×ˢ Set.univ) := by
            change P (Xs i ⁻¹' Set.Iic t) = _
            rw [← Measure.map_apply (hXsm i) measurableSet_Iic, hmap i,
              Measure.map_apply measurable_fst measurableSet_Iic, Set.prod_univ]
          rw [measureReal_def, this, hlawIic, ENNReal.toReal_ofReal (hFX0 t)]
        have hFXlt : ∀ a b, a < b → Set.Icc a b ⊆ 𝒳 → D.FX a < D.FX b := by
          intro a b hab hsub
          have h1 := intervalIntegral.integral_Iic_sub_Iic (f := D.fX) (μ := volume) (a := a) (b := b)
            hfXint.integrableOn hfXint.integrableOn
          have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hfXint.intervalIntegrable
            (fun x hx => hfXpos x (hsub (Set.Ioo_subset_Icc_self hx))) hab
          unfold JointDensity.FX; linarith
        obtain ⟨ε0, hε0, hball⟩ := Metric.isOpen_iff.mp h𝒳o v hv𝒳
        set δ' := min δ ε0 / 2 with hδ'
        have hδ'pos : 0 < δ' := by positivity
        have hδ'δ : δ' < δ := by have := min_le_left δ ε0; linarith
        have hδ'ε : δ' < ε0 := by have := min_le_right δ ε0; linarith
        have hIcc : ∀ a b, v - δ' ≤ a → b ≤ v + δ' → Set.Icc a b ⊆ 𝒳 := by
          intro a b ha hb x hx
          apply hball
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hx.1, hx.2]
        have hlo : D.FX (v - δ') < α := hv ▸ hFXlt _ _ (by linarith) (hIcc _ _ le_rfl (by linarith))
        have hhi : α < D.FX (v + δ') := hv ▸ hFXlt _ _ (by linarith) (hIcc _ _ (by linarith) le_rfl)
        have hSLLN : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ •
            ∑ i ∈ Finset.range n, (if Xs i ω ≤ t then (1 : ℝ) else 0)) atTop (𝓝 (D.FX t)) := by
          intro t
          set h : ((Fin d' → ℝ) × ℝ) × (Fin d' → ℝ) → ℝ :=
            fun q => if M.X q.1.1 q.1.2 ≤ t then 1 else 0 with hh
          have hhm : Measurable h :=
            Measurable.ite (measurableSet_le hXm2 measurable_const) measurable_const measurable_const
          have hL := strong_law_ae (μ := P) (fun i ω => h (Z1 i ω, W2 i ω))
            ((integrable_const (1 : ℝ)).mono' (hhm.comp (hS.1 0)).aestronglyMeasurable
              (ae_of_all _ fun ω => by
                simp only [hh, Function.comp]; split_ifs <;> norm_num))
            (fun i j hij => (hS.2.1.indepFun hij).comp hhm hhm)
            (fun i => (IdentDistrib.mk (hS.1 i).aemeasurable (hS.1 0).aemeasurable
              (by rw [hS.2.2 i, hS.2.2 0])).comp hhm)
          have hmean : P[fun ω => h (Z1 0 ω, W2 0 ω)] = D.FX t := by
            have : (fun ω => h (Z1 0 ω, W2 0 ω)) = {ω | Xs 0 ω ≤ t}.indicator 1 := by
              ext ω; simp only [hh, Set.indicator, Set.mem_setOf_eq, hXs, Pi.one_apply]
            rw [this, integral_indicator_one (measurableSet_le (hXsm 0) measurable_const), hPX]
          filter_upwards [hL] with ω hω
          rw [hmean] at hω
          rw [hXs]; exact hω
        have hcount : ∀ (n : ℕ) (ω : Ω) (t : ℝ),
            ((Finset.univ.filter (fun j : Fin n => M.X (Z1 j ω).1 (Z1 j ω).2 ≤ t)).card : ℝ) =
              ∑ i ∈ Finset.range n, (if Xs i ω ≤ t then (1 : ℝ) else 0) := by
          intro n ω t
          rw [Finset.card_filter, Nat.cast_sum,
            ← Fin.sum_univ_eq_sum_range (fun i => if Xs i ω ≤ t then (1 : ℝ) else 0)]
          simp [hXs]
        have hdet : ∀ n : ℕ, 0 < n → ∀ ω,
            (∑ i ∈ Finset.range n, (if Xs i ω ≤ v - δ' then (1 : ℝ) else 0)) < α * n →
            α * n < ∑ i ∈ Finset.range n, (if Xs i ω ≤ v + δ' then (1 : ℝ) else 0) →
            |vTilde M Z1 α n ω - v| < δ := by
          intro n hn ω h1 h2
          unfold vTilde
          rw [dif_pos hn]
          have hk : ((CoVaRMC.Batching.rankIdx α n hn : Fin n) : ℕ) = ⌈α * n⌉₊ - 1 := by
            have hc1 : ⌈α * n⌉₊ ≤ n := Nat.ceil_le.mpr (by
              have : (0:ℝ) ≤ n := by positivity
              nlinarith)
            simp only [CoVaRMC.Batching.rankIdx]
            omega
          have hup := (hB4card n (fun i : Fin n => M.X (Z1 i ω).1 (Z1 i ω).2)
            (CoVaRMC.Batching.rankIdx α n hn) (v + δ')).mpr (by
              rw [hk]
              have h3 : α * n ≤ ((Finset.univ.filter
                  (fun j : Fin n => M.X (Z1 j ω).1 (Z1 j ω).2 ≤ v + δ')).card : ℝ) := by
                rw [hcount]; exact h2.le
              have h4 := Nat.ceil_le.mpr h3
              have h5 : 0 < ⌈α * n⌉₊ := Nat.ceil_pos.mpr (by
                have : (0:ℝ) < n := by exact_mod_cast hn
                positivity)
              omega)
          have hlow : ¬ ImpactInvesting.Portfolio.orderStat (fun i : Fin n => M.X (Z1 i ω).1 (Z1 i ω).2)
              (CoVaRMC.Batching.rankIdx α n hn) ≤ v - δ' := by
            rw [hB4card, hk]
            have h3 : ((Finset.univ.filter
                (fun j : Fin n => M.X (Z1 j ω).1 (Z1 j ω).2 ≤ v - δ')).card : ℝ) < α * n := by
              rw [hcount]; exact h1
            have h4 : ((Finset.univ.filter
                (fun j : Fin n => M.X (Z1 j ω).1 (Z1 j ω).2 ≤ v - δ')).card : ℝ) < ⌈α * n⌉₊ :=
              lt_of_lt_of_le h3 (Nat.le_ceil _)
            have h5 := (Nat.cast_lt (α := ℝ)).mp h4
            omega
          rw [abs_lt]
          constructor <;> linarith [not_le.mp hlow]
        have hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
            (∑ i ∈ Finset.range n, (if Xs i ω ≤ v - δ' then (1 : ℝ) else 0)) < α * n ∧
            α * n < ∑ i ∈ Finset.range n, (if Xs i ω ≤ v + δ' then (1 : ℝ) else 0) := by
          filter_upwards [hSLLN (v - δ'), hSLLN (v + δ')] with ω h1 h2
          filter_upwards [h1.eventually (gt_mem_nhds hlo), h2.eventually (lt_mem_nhds hhi),
            eventually_gt_atTop 0] with n e1 e2 hn0
          have hnpos : (0:ℝ) < n := by exact_mod_cast hn0
          rw [smul_eq_mul, inv_mul_lt_iff₀ hnpos] at e1
          rw [smul_eq_mul, lt_inv_mul_iff₀ hnpos] at e2
          constructor <;> linarith
        have hSm : ∀ n t, Measurable (fun ω => ∑ i ∈ Finset.range n,
            (if Xs i ω ≤ t then (1 : ℝ) else 0)) := by
          intro n t
          refine Finset.measurable_sum _ fun i _ => ?_
          exact Measurable.ite (measurableSet_le (hXsm i) measurable_const)
            measurable_const measurable_const
        set bad : ℕ → Set Ω := fun n => {ω | ¬ ((∑ i ∈ Finset.range n,
            (if Xs i ω ≤ v - δ' then (1 : ℝ) else 0)) < α * n ∧
            α * n < ∑ i ∈ Finset.range n, (if Xs i ω ≤ v + δ' then (1 : ℝ) else 0))} with hbad
        have hbadm : ∀ n, MeasurableSet (bad n) := by
          intro n
          exact ((measurableSet_lt (hSm n _) measurable_const).inter
            (measurableSet_lt measurable_const (hSm n _))).compl
        have hTIM : TendstoInMeasure P (fun n ω => (bad n).indicator (fun _ => (1 : ℝ)) ω) atTop
            (fun _ => 0) := by
          refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
          · exact (measurable_const.indicator (hbadm n)).aestronglyMeasurable
          · filter_upwards [hae] with ω hω
            apply tendsto_const_nhds.congr'
            filter_upwards [hω] with n hn
            rw [Set.indicator_of_notMem (by simpa [hbad] using hn)]
        have hT := (hTIM (1/2) (by norm_num)).comp hn1t
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
          (fun _ => bot_le) (fun ν => measure_mono ?_)
        intro ω hω
        simp only [Set.mem_setOf_eq] at hω
        have hmem : ω ∈ bad (n1 ν) := by
          intro hgood
          exact absurd hω (not_le.mpr (hdet (n1 ν) (hn1 ν) ω hgood.1 hgood.2))
        simp only [Set.mem_setOf_eq, Set.indicator_of_mem hmem, Real.dist_eq, sub_zero]
        norm_num

      have L7 : TendstoInMeasure P
          (fun ν ω => (n2 ν : ℝ)⁻¹ * ∑ k ∈ Finset.range (n2 ν), M.Qy y (vTilde M Z1 α (n1 ν) ω) (W2 k ω)
            - EQy M y (vTilde M Z1 α (n1 ν) ω)) atTop (fun _ => 0) ∧
        TendstoInMeasure P
          (fun ν ω => (n2 ν : ℝ)⁻¹ * ∑ k ∈ Finset.range (n2 ν), M.Qx (vTilde M Z1 α (n1 ν) ω) (W2 k ω)
            - EQ M (vTilde M Z1 α (n1 ν) ω)) atTop (fun _ => 0) := by
        have hn2 : Tendsto n2 atTop atTop := hn2t
        clear hQy hQx IDENT CONS
        classical
        obtain ⟨hA2Qx, -, hEQd, -, -⟩ := hA2
        haveI hstdW : IsProbabilityMeasure (stdW d') := by unfold stdW; infer_instance
        -- B1: basic facts
        have hq1 : ∀ w x, 0 ≤ M.q1 w x := by
          intro w x
          unfold DeltaGamma.q1 DeltaGamma.lam
          split_ifs
          · exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.sqrt_nonneg _)
          · exact le_rfl
        have hq2 : ∀ w x, 0 ≤ M.q2 w x := by
          intro w x
          unfold DeltaGamma.q2 DeltaGamma.lam
          split_ifs
          · exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.sqrt_nonneg _)
          · exact le_rfl
        have hQy0 : ∀ x w, 0 ≤ M.Qy y x w := by
          intro x w
          unfold DeltaGamma.Qy
          refine add_nonneg ?_ ?_
          · split_ifs
            · exact hq1 w x
            · exact le_rfl
          · split_ifs
            · exact hq2 w x
            · exact le_rfl
        have hQyle : ∀ x w, M.Qy y x w ≤ M.Qx x w := by
          intro x w
          unfold DeltaGamma.Qy DeltaGamma.Qx
          refine add_le_add ?_ ?_
          · split_ifs
            · exact le_rfl
            · exact hq1 w x
          · split_ifs
            · exact le_rfl
            · exact hq2 w x
        have hcxi : Continuous (fun p : ℝ × (Fin d' → ℝ) => M.xi1 p.2) := by
          unfold DeltaGamma.xi1; fun_prop
        have hceta : Continuous (fun p : ℝ × (Fin d' → ℝ) => M.eta p.2) := by
          unfold DeltaGamma.eta; fun_prop
        have hclam : Continuous (fun p : ℝ × (Fin d' → ℝ) => M.lam p.2 p.1) := by
          unfold DeltaGamma.lam; fun_prop
        have hcr1 : Continuous (fun p : ℝ × (Fin d' → ℝ) => M.r1 p.2 p.1) := by
          unfold DeltaGamma.r1; fun_prop
        have hcr2 : Continuous (fun p : ℝ × (Fin d' → ℝ) => M.r2 p.2 p.1) := by
          unfold DeltaGamma.r2; fun_prop
        have hmg : MeasurableSet {p : ℝ × (Fin d' → ℝ) | M.gStar p.2 < p.1} := by
          unfold DeltaGamma.gStar
          exact measurableSet_lt (hcxi.measurable.sub measurable_const) measurable_fst
        have hmq1 : Measurable (fun p : ℝ × (Fin d' → ℝ) => M.q1 p.2 p.1) := by
          unfold DeltaGamma.q1
          exact Measurable.ite hmg
            (((measurable_gaussianPDFReal 0 1).comp hcr1.measurable).div hclam.measurable)
            measurable_const
        have hmq2 : Measurable (fun p : ℝ × (Fin d' → ℝ) => M.q2 p.2 p.1) := by
          unfold DeltaGamma.q2
          exact Measurable.ite hmg
            (((measurable_gaussianPDFReal 0 1).comp hcr2.measurable).div hclam.measurable)
            measurable_const
        have hQxm : Measurable (fun p : ℝ × (Fin d' → ℝ) => M.Qx p.1 p.2) := by
          unfold DeltaGamma.Qx
          exact hmq1.add hmq2
        have hQym : Measurable (fun p : ℝ × (Fin d' → ℝ) => M.Qy y p.1 p.2) := by
          unfold DeltaGamma.Qy
          refine Measurable.add (Measurable.ite ?_ hmq1 measurable_const)
            (Measurable.ite ?_ hmq2 measurable_const)
          · unfold DeltaGamma.Y1
            exact measurableSet_le ((hceta.add (continuous_const.mul hcr1)).add
              (continuous_const.mul (hcr1.pow 2))).measurable measurable_const
          · unfold DeltaGamma.Y2
            exact measurableSet_le ((hceta.add (continuous_const.mul hcr2)).add
              (continuous_const.mul (hcr2.pow 2))).measurable measurable_const
        have hQx0 : ∀ x w, 0 ≤ M.Qx x w := fun x w => add_nonneg (hq1 w x) (hq2 w x)
        -- B2a: level sets of gStar are null (from continuity of EQ)
        have hlevel : ∀ x0 : ℝ, stdW d' {w | M.gStar w = x0} = 0 := by
          clear * - hγ hq2 hQx0 hA2Qx hEQd hstdW
          intro x0
          by_contra hp
          have hgm : Measurable M.gStar := by
            unfold DeltaGamma.gStar DeltaGamma.xi1; fun_prop
          have hSm : MeasurableSet {w | M.gStar w = x0} := measurableSet_eq_fun hgm measurable_const
          obtain ⟨p, hpdef⟩ : ∃ p, p = (stdW d').real {w | M.gStar w = x0} := ⟨_, rfl⟩
          have hp0 : 0 < p := by
            rw [hpdef, measureReal_def]; exact ENNReal.toReal_pos hp (measure_ne_top _ _)
          obtain ⟨L, hL⟩ : ∃ L, L = √(4 * M.γ1d) := ⟨_, rfl⟩
          obtain ⟨B, hB⟩ : ∃ B, B = (|M.δ1d| + L) / (2 * M.γ1d) := ⟨_, rfl⟩
          have hφB : 0 < gaussianPDFReal 0 1 B := gaussianPDFReal_pos _ _ _ one_ne_zero
          obtain ⟨c, hc⟩ : ∃ c, c = p * gaussianPDFReal 0 1 B := ⟨_, rfl⟩
          have hc0 : 0 < c := by rw [hc]; exact mul_pos hp0 hφB
          have hlow : ∀ x, x0 < x → x ≤ x0 + 1 → c / √(4 * M.γ1d * (x - x0)) ≤ EQ M x := by
            intro x hx1 hx2
            have hpos : 0 < 4 * M.γ1d * (x - x0) := mul_pos (by linarith only [hγ]) (by linarith only [hx1])
            have hlpos : 0 < √(4 * M.γ1d * (x - x0)) := Real.sqrt_pos.mpr hpos
            have hpt : ∀ w ∈ {w | M.gStar w = x0},
                gaussianPDFReal 0 1 B / √(4 * M.γ1d * (x - x0)) ≤ M.Qx x w := by
              intro w hw
              simp only [Set.mem_ofPred_eq] at hw
              have hxi : M.xi1 w = x0 + M.δ1d ^ 2 / (4 * M.γ1d) := by
                rw [← hw]; unfold DeltaGamma.gStar; ring
              have hlam : M.lam w x = √(4 * M.γ1d * (x - x0)) := by
                unfold DeltaGamma.lam; rw [hxi]; congr 1; field_simp; ring
              have hq1 : M.q1 w x = gaussianPDFReal 0 1 (M.r1 w x) / √(4 * M.γ1d * (x - x0)) := by
                unfold DeltaGamma.q1; rw [if_pos (by rw [hw]; exact hx1), hlam]
              have hlamL : √(4 * M.γ1d * (x - x0)) ≤ L := by
                rw [hL]; apply Real.sqrt_le_sqrt
                have := mul_le_mul_of_nonneg_left (show x - x0 ≤ 1 by linarith only [hx2])
                  (show (0:ℝ) ≤ 4 * M.γ1d by linarith only [hγ])
                linarith only [this]
              have hr1 : |M.r1 w x| ≤ B := by
                unfold DeltaGamma.r1; rw [hlam, hB, abs_div, abs_of_pos (by linarith only [hγ] : (0:ℝ) < 2 * M.γ1d)]
                apply div_le_div_of_nonneg_right _ (by linarith only [hγ])
                have h1 := abs_add_le (-M.δ1d) (-√(4 * M.γ1d * (x - x0)))
                rw [abs_neg, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
                rw [show -M.δ1d - √(4 * M.γ1d * (x - x0)) = -M.δ1d + -√(4 * M.γ1d * (x - x0)) by ring]
                linarith only [h1, hlamL]
              have hφ : gaussianPDFReal 0 1 B ≤ gaussianPDFReal 0 1 (M.r1 w x) := by
                simp only [gaussianPDFReal]
                apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
                apply Real.exp_le_exp.mpr
                have hsq : (M.r1 w x - 0) ^ 2 ≤ (B - 0) ^ 2 := by
                  rw [sub_zero, sub_zero, ← sq_abs (M.r1 w x)]
                  exact pow_le_pow_left₀ (abs_nonneg _) hr1 2
                apply div_le_div_of_nonneg_right _ (by norm_num)
                linarith only [hsq]
              unfold DeltaGamma.Qx
              rw [hq1]
              have := div_le_div_of_nonneg_right hφ hlpos.le
              linarith only [this, hq2 w x]
            calc c / √(4 * M.γ1d * (x - x0))
                = ∫ _ in {w | M.gStar w = x0}, gaussianPDFReal 0 1 B / √(4 * M.γ1d * (x - x0)) ∂(stdW d') := by
                  rw [setIntegral_const, smul_eq_mul, ← hpdef, hc, mul_div_assoc]
              _ ≤ ∫ w in {w | M.gStar w = x0}, M.Qx x w ∂(stdW d') :=
                  setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) (hA2Qx x).integrableOn hSm hpt
              _ ≤ ∫ w, M.Qx x w ∂(stdW d') :=
                  setIntegral_le_integral (hA2Qx x) (Filter.Eventually.of_forall (hQx0 x))
              _ = EQ M x := rfl
          obtain ⟨δ', hδ', hδ'c⟩ := Metric.continuousAt_iff.mp (hEQd.continuous.continuousAt (x := x0)) 1 one_pos
          obtain ⟨K, hK⟩ : ∃ K, K = |EQ M x0| + 2 := ⟨_, rfl⟩
          have hK0 : 0 < K := by rw [hK]; linarith only [abs_nonneg (EQ M x0)]
          obtain ⟨t, ht⟩ : ∃ t, t = min (min (δ' / 2) (1 / 2)) ((c / K) ^ 2 / (4 * M.γ1d)) := ⟨_, rfl⟩
          have hγ4 : (0:ℝ) < 4 * M.γ1d := by linarith only [hγ]
          have hcK : 0 < c / K := div_pos hc0 hK0
          have ht0 : 0 < t := by
            rw [ht]; exact lt_min (lt_min (by linarith only [hδ']) (by norm_num)) (div_pos (pow_pos hcK 2) hγ4)
          have ht1 : t ≤ δ' / 2 := by rw [ht]; exact (min_le_left _ _).trans (min_le_left _ _)
          have ht2 : t ≤ 1 / 2 := by rw [ht]; exact (min_le_left _ _).trans (min_le_right _ _)
          have ht3 : t ≤ (c / K) ^ 2 / (4 * M.γ1d) := by rw [ht]; exact min_le_right _ _
          have hlo := hlow (x0 + t) (by linarith only [ht0]) (by linarith only [ht2])
          have hsq : √(4 * M.γ1d * (x0 + t - x0)) ≤ c / K := by
            rw [show x0 + t - x0 = t by ring]
            calc √(4 * M.γ1d * t) ≤ √((c / K) ^ 2) := by
                  apply Real.sqrt_le_sqrt
                  have := mul_le_mul_of_nonneg_left ht3 hγ4.le
                  rwa [mul_div_cancel₀ _ hγ4.ne'] at this
              _ = c / K := Real.sqrt_sq hcK.le
          have hspos : 0 < √(4 * M.γ1d * (x0 + t - x0)) :=
            Real.sqrt_pos.mpr (mul_pos hγ4 (by linarith only [ht0]))
          have hge : K ≤ c / √(4 * M.γ1d * (x0 + t - x0)) := by
            have := div_le_div_of_nonneg_left hc0.le hspos hsq
            rwa [div_div_cancel₀ hc0.ne'] at this
          have hd := hδ'c (x := x0 + t) (by
            rw [Real.dist_eq, show x0 + t - x0 = t by ring, abs_of_pos ht0]; linarith only [ht1, hδ'])
          rw [Real.dist_eq] at hd
          have := (abs_lt.mp hd).2
          linarith only [this, hge, hlo, hK, le_abs_self (EQ M x0)]
        -- B2b: continuity of Q(·, w) off the level set
        have hcont : ∀ x0 w, M.gStar w ≠ x0 → ContinuousAt (fun x => M.Qx x w) x0 := by
          clear hQxm hQym hq1 hq2 hQy0 hQyle hQx0 hlevel
          intro x0 w hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hev : ∀ᶠ x in 𝓝 x0, M.gStar w < x := eventually_gt_nhds hlt
            have hφ : Continuous (gaussianPDFReal 0 1) := by
              rw [gaussianPDFReal_def]; fun_prop
            have hpos : 0 < M.δ1d ^ 2 + 4 * M.γ1d * (x0 - M.xi1 w) := by
              have h4 : 0 < 4 * M.γ1d := by linarith only [hγ]
              have h1 := mul_lt_mul_of_pos_left hlt h4
              have h2 : 4 * M.γ1d * (M.δ1d ^ 2 / (4 * M.γ1d)) = M.δ1d ^ 2 :=
                mul_div_cancel₀ _ h4.ne'
              unfold DeltaGamma.gStar at h1
              rw [mul_sub, h2] at h1
              linarith only [h1]
            have hlamc : Continuous (fun x => M.lam w x) := by
              unfold DeltaGamma.lam; fun_prop
            have hlam0 : M.lam w x0 ≠ 0 := by
              unfold DeltaGamma.lam; exact (Real.sqrt_pos.mpr hpos).ne'
            have hr1 : Continuous (fun x => M.r1 w x) := by
              unfold DeltaGamma.r1; exact (continuous_const.sub hlamc).div_const _
            have hr2 : Continuous (fun x => M.r2 w x) := by
              unfold DeltaGamma.r2; exact (continuous_const.add hlamc).div_const _
            have hc : ContinuousAt (fun x => gaussianPDFReal 0 1 (M.r1 w x) / M.lam w x
                + gaussianPDFReal 0 1 (M.r2 w x) / M.lam w x) x0 :=
              (((hφ.comp hr1).continuousAt).div hlamc.continuousAt hlam0).add
                (((hφ.comp hr2).continuousAt).div hlamc.continuousAt hlam0)
            refine hc.congr ?_
            filter_upwards [hev] with x hx
            simp only [DeltaGamma.Qx, DeltaGamma.q1, DeltaGamma.q2, if_pos hx]
          · have hev : ∀ᶠ x in 𝓝 x0, x < M.gStar w := eventually_lt_nhds hgt
            refine (continuousAt_const (y := (0 : ℝ))).congr ?_
            filter_upwards [hev] with x hx
            simp only [DeltaGamma.Qx, DeltaGamma.q1, DeltaGamma.q2, if_neg (not_lt.mpr hx.le), add_zero]
        -- B2c: uniform integrability on compacts
        have hUI : ∀ R : ℝ, ∀ η > 0, ∃ T > 0, ∀ x, |x| ≤ R →
            ∫ w, max (M.Qx x w - T) 0 ∂(stdW d') ≤ η := by
          clear hq1 hq2 hQy0 hQyle hQym hQxm hγ hFc hA1 hv hc hlaw hS hn1 hn2 hα hβ
          have gen : ∀ (μ : Measure (Fin d' → ℝ)) [IsProbabilityMeasure μ] (Q : ℝ → (Fin d' → ℝ) → ℝ)
              (Nl : ℝ → Set (Fin d' → ℝ)), (∀ x w, 0 ≤ Q x w) → (∀ x, Integrable (Q x) μ) →
              Continuous (fun x => ∫ w, Q x w ∂μ) → (∀ x0, μ (Nl x0) = 0) →
              (∀ x0 w, w ∉ Nl x0 → ContinuousAt (fun x => Q x w) x0) →
              ∀ R : ℝ, ∀ η > 0, ∃ T > 0, ∀ x, |x| ≤ R → ∫ w, max (Q x w - T) 0 ∂μ ≤ η := by
            intro μ _ Q Nl hQ0 hint hEc hN hc
            intro R η hη
            by_contra hcon
            push_neg at hcon
            choose x hxR hx using fun j : ℕ => hcon ((j : ℝ) + 1) (by positivity)
            obtain ⟨xs, -, φ, hφ, hlim⟩ := (isCompact_Icc (a := -R) (b := R)).tendsto_subseq
              (x := x) (fun j => abs_le.mp (hxR j))
            have hae : ∀ᵐ w ∂μ, Tendsto (fun j => Q (x (φ j)) w) atTop (𝓝 (Q xs w)) := by
              filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hN xs)] with w hw
              exact (hc xs w hw).tendsto.comp hlim
            have hT : Tendsto (fun j => ((φ j : ℕ) : ℝ) + 1) atTop atTop :=
              tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
            -- three pieces
            have hE : Tendsto (fun j => ∫ w, Q (x (φ j)) w ∂μ - ∫ w, Q xs w ∂μ) atTop (𝓝 0) := by
              have := ((hEc.tendsto xs).comp hlim).sub_const (∫ w, Q xs w ∂μ)
              simp only [sub_self] at this
              exact this
            have hA : Tendsto (fun j => ∫ w, max (Q xs w - Q (x (φ j)) w) 0 ∂μ) atTop (𝓝 0) := by
              have := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun j w => max (Q xs w - Q (x (φ j)) w) 0)
                (f := fun _ => (0 : ℝ)) (Q xs)
                (fun j => ((hint xs).sub (hint (x (φ j)))).pos_part.aestronglyMeasurable) (hint xs)
                (fun j => Eventually.of_forall fun w => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                  exact max_le (by linarith only [hQ0 (x (φ j)) w]) (hQ0 xs w))
                (by
                  filter_upwards [hae] with w hw
                  have := ((tendsto_const_nhds (x := Q xs w)).sub hw).max (tendsto_const_nhds (x := (0:ℝ)))
                  simpa only [sub_self, max_self] using this)
              simpa only [integral_zero] using this
            have hB : Tendsto (fun j => ∫ w, max (Q xs w - (((φ j : ℕ) : ℝ) + 1)) 0 ∂μ) atTop (𝓝 0) := by
              have := tendsto_integral_of_dominated_convergence (μ := μ)
                (F := fun j w => max (Q xs w - (((φ j : ℕ) : ℝ) + 1)) 0)
                (f := fun _ => (0 : ℝ)) (Q xs)
                (fun j => ((hint xs).sub (integrable_const _)).pos_part.aestronglyMeasurable) (hint xs)
                (fun j => Eventually.of_forall fun w => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                  exact max_le (by linarith only [(φ j : ℕ).cast_nonneg (α := ℝ)]) (hQ0 xs w))
                (Eventually.of_forall fun w => by
                  refine tendsto_const_nhds.congr' ?_
                  filter_upwards [hT.eventually_gt_atTop (Q xs w)] with j hj
                  exact (max_eq_right (by linarith only [hj])).symm)
              simpa only [integral_zero] using this
            have hup : Tendsto (fun j => (∫ w, Q (x (φ j)) w ∂μ - ∫ w, Q xs w ∂μ)
                + 2 * ∫ w, max (Q xs w - Q (x (φ j)) w) 0 ∂μ
                + ∫ w, max (Q xs w - (((φ j : ℕ) : ℝ) + 1)) 0 ∂μ) atTop (𝓝 0) := by
              simpa using (hE.add (hA.const_mul 2)).add hB
            have hle : ∀ j, ∫ w, max (Q (x (φ j)) w - (((φ j : ℕ) : ℝ) + 1)) 0 ∂μ ≤
                (∫ w, Q (x (φ j)) w ∂μ - ∫ w, Q xs w ∂μ)
                + 2 * ∫ w, max (Q xs w - Q (x (φ j)) w) 0 ∂μ
                + ∫ w, max (Q xs w - (((φ j : ℕ) : ℝ) + 1)) 0 ∂μ := by
              intro j
              set T : ℝ := ((φ j : ℕ) : ℝ) + 1
              have i1 := hint (x (φ j))
              have i2 := hint xs
              have i3 : Integrable (fun w => max (Q xs w - Q (x (φ j)) w) 0) μ := (i2.sub i1).pos_part
              have i4 : Integrable (fun w => max (Q xs w - T) 0) μ := (i2.sub (integrable_const T)).pos_part
              have i5 : Integrable (fun w => max (Q (x (φ j)) w - T) 0) μ :=
                (i1.sub (integrable_const T)).pos_part
              have j1 : Integrable (fun w => Q (x (φ j)) w - Q xs w) μ := i1.sub i2
              have j2 : Integrable (fun w => 2 * max (Q xs w - Q (x (φ j)) w) 0) μ := i3.const_mul 2
              have j12 : Integrable (fun w => Q (x (φ j)) w - Q xs w + 2 * max (Q xs w - Q (x (φ j)) w) 0) μ :=
                j1.add j2
              have key : ∫ w, max (Q (x (φ j)) w - T) 0 ∂μ ≤ ∫ w, (Q (x (φ j)) w - Q xs w
                  + 2 * max (Q xs w - Q (x (φ j)) w) 0) + max (Q xs w - T) 0 ∂μ :=
                integral_mono i5 (j12.add i4) (fun w => ?_)
              · rw [integral_add j12 i4, integral_add j1 j2, integral_sub i1 i2, integral_const_mul] at key
                exact key
              rcases le_total (Q xs w) (Q (x (φ j)) w) with h | h
              · rw [max_eq_right (by linarith only [h] : Q xs w - Q (x (φ j)) w ≤ 0)]
                exact max_le (by linarith only [le_max_left (Q xs w - T) 0])
                  (by linarith only [h, le_max_right (Q xs w - T) 0])
              · rw [max_eq_left (by linarith only [h] : 0 ≤ Q xs w - Q (x (φ j)) w)]
                exact max_le (by linarith only [h, le_max_left (Q xs w - T) 0])
                  (by linarith only [h, le_max_right (Q xs w - T) 0])
            have hlow : Tendsto (fun j => ∫ w, max (Q (x (φ j)) w - (((φ j : ℕ) : ℝ) + 1)) 0 ∂μ) atTop (𝓝 0) :=
              tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
                (fun j => integral_nonneg fun w => le_max_right _ _) hle
            have hev := hlow.eventually (gt_mem_nhds hη)
            obtain ⟨j, hj⟩ := hev.exists
            exact absurd (hx (φ j)) (not_lt.mpr hj.le)
          exact gen (stdW d') M.Qx (fun x0 => {w | M.gStar w = x0}) hQx0 hA2Qx hEQd.continuous hlevel
            (fun x0 w hw => hcont x0 w hw)
        -- B3: truncated weak LLN on the product space
        have hWLLN : ∀ (f : ℝ → (Fin d' → ℝ) → ℝ), Measurable (fun p : ℝ × (Fin d' → ℝ) => f p.1 p.2) →
            (∀ x w, 0 ≤ f x w) → (∀ x, Integrable (f x) (stdW d')) →
            ∀ (x T ε : ℝ) (N : ℕ), 0 < T → 0 < ε → 0 < N →
            (Measure.pi (fun _ : Fin N => stdW d'))
                {b | ε ≤ |(N : ℝ)⁻¹ * ∑ k, f x (b k) - ∫ w, f x w ∂(stdW d')|}
              ≤ ENNReal.ofReal (4 * T ^ 2 / (N * ε ^ 2) + 4 * (∫ w, max (f x w - T) 0 ∂(stdW d')) / ε) := by
          clear * - hstdW
          intro f hfm hf0 hfi x T ε N hT hε hN
          obtain ⟨μ, hμ⟩ : ∃ μ, μ = stdW d' := ⟨_, rfl⟩
          rw [← hμ] at hstdW hfi ⊢
          have hfxm : Measurable (f x) := hfm.comp measurable_prodMk_left
          obtain ⟨g, hg⟩ : ∃ g : (Fin d' → ℝ) → ℝ, g = fun w => min (f x w) T := ⟨_, rfl⟩
          obtain ⟨h, hh⟩ : ∃ h : (Fin d' → ℝ) → ℝ, h = fun w => max (f x w - T) 0 := ⟨_, rfl⟩
          have hgm : Measurable g := hg ▸ hfxm.min measurable_const
          have hhm : Measurable h := hh ▸ (hfxm.sub measurable_const).max measurable_const
          have hgb : ∀ w, g w ∈ Set.Icc 0 T := fun w => by
            rw [hg]; exact ⟨le_min (hf0 x w) hT.le, min_le_right _ _⟩
          have hh0 : ∀ w, 0 ≤ h w := fun w => by rw [hh]; exact le_max_right _ _
          have hgi : Integrable g μ :=
            (integrable_const T).mono' hgm.aestronglyMeasurable (Eventually.of_forall fun w => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hgb w).1]; exact (hgb w).2)
          have hhi : Integrable h μ := hh ▸ ((hfi x).sub (integrable_const T)).pos_part
          have hfgh : ∀ w, f x w = g w + h w := fun w => by
            rw [hg, hh]; simp only
            rcases le_total (f x w) T with h1 | h1
            · rw [min_eq_left h1, max_eq_right (by linarith)]; ring
            · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
          have hEf : ∫ w, f x w ∂μ = ∫ w, g w ∂μ + ∫ w, h w ∂μ := by
            rw [← integral_add hgi hhi]; exact integral_congr_ae (Eventually.of_forall hfgh)
          have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hmean : ∀ φ : (Fin d' → ℝ) → ℝ, Integrable φ μ →
              ∫ b, (N : ℝ)⁻¹ * ∑ k, φ (b k) ∂(Measure.pi (fun _ : Fin N => μ)) = ∫ w, φ w ∂μ := by
            intro φ hφ
            rw [integral_const_mul, integral_finsetSum _ (fun k _ => integrable_comp_eval hφ)]
            rw [Finset.sum_congr rfl (fun k _ =>
              integral_comp_eval (μ := fun _ : Fin N => μ) (i := k) hφ.aestronglyMeasurable)]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
          set PP := Measure.pi (fun _ : Fin N => μ) with hPP
          -- split the event
          have hsub : {b : Fin N → Fin d' → ℝ | ε ≤ |(N : ℝ)⁻¹ * ∑ k, f x (b k) - ∫ w, f x w ∂μ|} ⊆
              {b | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ k, g (b k) - ∫ w, g w ∂μ|} ∪
              {b | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ|} := by
            intro b hb
            simp only [Set.mem_ofPred_eq, Set.mem_union] at hb ⊢
            by_contra hcon
            push Not at hcon
            have e : (N : ℝ)⁻¹ * ∑ k, f x (b k) - ∫ w, f x w ∂μ =
                ((N : ℝ)⁻¹ * ∑ k, g (b k) - ∫ w, g w ∂μ) + ((N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ) := by
              rw [hEf]; simp_rw [hfgh, Finset.sum_add_distrib]; ring
            rw [e] at hb
            linarith only [hb, abs_add_le ((N : ℝ)⁻¹ * ∑ k, g (b k) - ∫ w, g w ∂μ)
              ((N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ), hcon.1, hcon.2]
          -- Chebyshev part
          have hS1m : Measurable (fun b : Fin N → Fin d' → ℝ => (N : ℝ)⁻¹ * ∑ k, g (b k)) := by
            fun_prop
          have hS1b : ∀ b : Fin N → Fin d' → ℝ, (N : ℝ)⁻¹ * ∑ k, g (b k) ∈ Set.Icc 0 T := by
            intro b
            refine ⟨mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun k _ => (hgb _).1), ?_⟩
            have : ∑ k, g (b k) ≤ ∑ _k : Fin N, T := Finset.sum_le_sum fun k _ => (hgb _).2
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
            rw [inv_mul_le_iff₀ hNpos]; exact this
          have hS1L : MemLp (fun b : Fin N → Fin d' → ℝ => (N : ℝ)⁻¹ * ∑ k, g (b k)) 2 PP :=
            memLp_of_bounded (Eventually.of_forall hS1b) hS1m.aestronglyMeasurable 2
          have hVar : variance (fun b : Fin N → Fin d' → ℝ => (N : ℝ)⁻¹ * ∑ k, g (b k)) PP ≤
              T ^ 2 / (4 * N) := by
            rw [variance_const_mul]
            have e2 : (fun b : Fin N → Fin d' → ℝ => ∑ k, g (b k)) = ∑ k : Fin N, fun b => g (b k) := by
              ext b; simp
            have hgL : MemLp g 2 μ := memLp_of_bounded (Eventually.of_forall hgb) hgm.aestronglyMeasurable 2
            rw [e2, hPP, variance_sum_pi (X := fun _ => g) (fun _ => hgL)]
            have hvg : variance g μ ≤ ((T - 0) / 2) ^ 2 :=
              variance_le_sq_of_bounded (Eventually.of_forall hgb) hgm.aemeasurable
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by positivity)]
            have : (N : ℝ) * variance g μ * (4 * N) ≤ (N : ℝ) * ((T - 0) / 2) ^ 2 * (4 * N) := by gcongr
            nlinarith
          have hC := meas_ge_le_variance_div_sq hS1L (c := ε / 2) (by linarith)
          rw [hmean g hgi] at hC
          have hP1 : PP {b | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ k, g (b k) - ∫ w, g w ∂μ|} ≤
              ENNReal.ofReal (4 * T ^ 2 / (N * ε ^ 2)) := by
            refine hC.trans (ENNReal.ofReal_le_ofReal ?_)
            calc variance (fun b : Fin N → Fin d' → ℝ => (N : ℝ)⁻¹ * ∑ k, g (b k)) PP / (ε / 2) ^ 2
                ≤ T ^ 2 / (4 * N) / (ε / 2) ^ 2 := by gcongr
              _ = T ^ 2 / (N * ε ^ 2) := by field_simp; ring
              _ ≤ 4 * T ^ 2 / (N * ε ^ 2) := by gcongr; linarith only [sq_nonneg T]
          -- Markov part
          have hS2i : Integrable (fun b : Fin N → Fin d' → ℝ => (N : ℝ)⁻¹ * ∑ k, h (b k)) PP :=
            (integrable_finsetSum _ (fun k _ => integrable_comp_eval hhi)).const_mul _
          have hEh0 : 0 ≤ ∫ w, h w ∂μ := integral_nonneg hh0
          have hS20 : ∀ b : Fin N → Fin d' → ℝ, 0 ≤ (N : ℝ)⁻¹ * ∑ k, h (b k) := fun b =>
            mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun k _ => hh0 _)
          have hM := mul_meas_ge_le_integral_of_nonneg
            (f := fun b : Fin N → Fin d' → ℝ => |(N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ|)
            (μ := PP) (Eventually.of_forall fun b => abs_nonneg _)
            ((hS2i.sub (integrable_const _)).abs) (ε / 2)
          have hI : ∫ b, |(N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ| ∂PP ≤ 2 * ∫ w, h w ∂μ := by
            calc ∫ b, |(N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ| ∂PP
                ≤ ∫ b, ((N : ℝ)⁻¹ * ∑ k, h (b k) + ∫ w, h w ∂μ) ∂PP := by
                  refine integral_mono (hS2i.sub (integrable_const _)).abs
                    (hS2i.add (integrable_const _)) fun b => ?_
                  rw [abs_le]; constructor <;> linarith only [hS20 b, hEh0]
              _ = 2 * ∫ w, h w ∂μ := by
                  rw [integral_add hS2i (integrable_const _), hmean h hhi, integral_const]
                  simp; ring
          have hP2 : PP {b | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ|} ≤
              ENNReal.ofReal (4 * (∫ w, h w ∂μ) / ε) := by
            rw [← ofReal_measureReal]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [le_div_iff₀ hε]
            nlinarith
          calc PP {b | ε ≤ |(N : ℝ)⁻¹ * ∑ k, f x (b k) - ∫ w, f x w ∂μ|}
              ≤ PP {b | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ k, g (b k) - ∫ w, g w ∂μ|} +
                PP {b | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ|} :=
                (measure_mono hsub).trans (measure_union_le _ _)
            _ ≤ ENNReal.ofReal (4 * T ^ 2 / (N * ε ^ 2)) + ENNReal.ofReal (4 * (∫ w, h w ∂μ) / ε) :=
                add_le_add hP1 hP2
            _ = _ := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity), hh]
        -- B4: measurability and tightness of the order statistic
        have hB4X : Measurable (fun q : (Fin d' → ℝ) × ℝ => M.X q.1 q.2) := by
          apply Continuous.measurable
          unfold DeltaGamma.X DeltaGamma.xi1
          fun_prop
        have hB4Z : ∀ i, Measurable (Z1 i) := fun i => measurable_fst.comp (hS.1 i)
        have hB4card : ∀ (N : ℕ) (x : Fin N → ℝ) (i : Fin N) (t : ℝ),
            ImpactInvesting.Portfolio.orderStat x i ≤ t ↔
              (i : ℕ) < (Finset.univ.filter (fun j => x j ≤ t)).card := by
          intro N x i t
          have hmono : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
          have hc : (Finset.univ.filter (fun j => x j ≤ t)).card =
              (Finset.univ.filter (fun m => x (Tuple.sort x m) ≤ t)).card := by
            apply Finset.card_equiv (Tuple.sort x).symm
            intro j; simp
          rw [hc]
          unfold ImpactInvesting.Portfolio.orderStat
          constructor
          · intro h
            have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun m => x (Tuple.sort x m) ≤ t) := by
              intro m hm
              simp only [Finset.mem_Iic] at hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact le_trans (hmono hm) h
            have := Finset.card_le_card hsub
            rw [Fin.card_Iic] at this
            omega
          · intro h
            by_contra hlt
            push_neg at hlt
            have hsub : Finset.univ.filter (fun m => x (Tuple.sort x m) ≤ t) ⊆ Finset.Iio i := by
              intro m hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              simp only [Finset.mem_Iio]
              by_contra hmi
              push_neg at hmi
              have := hmono hmi
              simp only [Function.comp] at this
              linarith
            have := Finset.card_le_card hsub
            rw [Fin.card_Iio] at this
            omega
        have hOSm : ∀ (N : ℕ) (i : Fin N),
            Measurable (fun x : Fin N → ℝ => ImpactInvesting.Portfolio.orderStat x i) := by
          intro N i
          apply measurable_of_Iic
          intro t
          have : (fun x : Fin N → ℝ => ImpactInvesting.Portfolio.orderStat x i) ⁻¹' Set.Iic t
              = {x | (i : ℕ) < ∑ j, (if x j ≤ t then 1 else 0 : ℕ)} := by
            ext x
            simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq, hB4card, Finset.sum_boole,
              Nat.cast_id]
          rw [this]
          refine measurableSet_lt measurable_const ?_
          refine Finset.measurable_sum _ fun j _ => ?_
          exact Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
            measurable_const measurable_const
        have hVmG : ∀ (S : Type) [MeasurableSpace S] (Z : ℕ → S → (Fin d' → ℝ) × ℝ),
            (∀ i, Measurable (Z i)) → ∀ n, Measurable (vTilde M Z α n) := by
          intro S _ Z hZ n
          unfold vTilde
          by_cases h : 0 < n
          · simp only [dif_pos h]
            exact (hOSm n _).comp (measurable_pi_lambda _ fun i => hB4X.comp (hZ i))
          · simp only [dif_neg h]; exact measurable_const
        have hVm : ∀ n, Measurable (vTilde M Z1 α n) := by
          intro n
          unfold vTilde
          by_cases h : 0 < n
          · simp only [dif_pos h]
            exact (hOSm n _).comp (measurable_pi_lambda _ fun i => hB4X.comp (hB4Z i))
          · simp only [dif_neg h]; exact measurable_const
        have htight : ∀ δ > 0, ∃ R : ℝ, ∀ n, P {ω | R < |vTilde M Z1 α n ω|} ≤ ENNReal.ofReal δ := by
          classical
          intro δ hδ
          obtain ⟨hα0, hα1⟩ := hα
          haveI : IsProbabilityMeasure (lawZ d') := by unfold lawZ; infer_instance
          have hlawZ1 : ∀ i, P.map (Z1 i) = lawZ d' := by
            intro i
            have h1 := hS.2.2 i
            have : P.map (Z1 i) = (P.map (fun ω => (Z1 i ω, W2 i ω))).map Prod.fst := by
              rw [Measure.map_map measurable_fst (hS.1 i)]; rfl
            rw [this, h1, Measure.map_fst_prod]; simp
          have hmarkov : ∀ (n : ℕ) (S : Set ((Fin d' → ℝ) × ℝ)), MeasurableSet S → ∀ c : ℝ, 0 < c →
              P.real {ω | c ≤ ((Finset.univ.filter (fun j : Fin n => Z1 j ω ∈ S)).card : ℝ)}
                ≤ n * (lawZ d').real S / c := by
            intro n S hSm c hc
            have hI : ∀ j : Fin n, Integrable (fun ω => (Z1 j ⁻¹' S).indicator (1 : Ω → ℝ) ω) P :=
              fun j => (integrable_const (1 : ℝ)).indicator (hB4Z j hSm)
            have hcnt : ∀ ω, ((Finset.univ.filter (fun j : Fin n => Z1 j ω ∈ S)).card : ℝ)
                = ∑ j : Fin n, (Z1 j ⁻¹' S).indicator (1 : Ω → ℝ) ω := by
              intro ω; simp [Set.indicator_apply]
            have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P)
              (f := fun ω => ∑ j : Fin n, (Z1 j ⁻¹' S).indicator (1 : Ω → ℝ) ω)
              (Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun j _ =>
                Set.indicator_nonneg (fun _ _ => zero_le_one) _)
              (integrable_finset_sum _ fun j _ => hI j) c
            rw [integral_finset_sum _ fun j _ => hI j] at h1
            have h2 : ∀ j : Fin n, ∫ ω, (Z1 j ⁻¹' S).indicator (1 : Ω → ℝ) ω ∂P = (lawZ d').real S := by
              intro j
              rw [integral_indicator_one (hB4Z j hSm), measureReal_def, measureReal_def,
                ← Measure.map_apply (hB4Z j) hSm, hlawZ1 j]
            simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
            simp_rw [hcnt]
            rw [le_div_iff₀ hc]; linarith
          -- choose R
          have hlim : ∀ (s : ℕ → Set ((Fin d' → ℝ) × ℝ)), (∀ m, MeasurableSet (s m)) → Antitone s →
              (∀ q, ∃ m, q ∉ s m) → ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, (lawZ d').real (s m) ≤ ε := by
            intro s hsm hanti hempty ε hε
            have ht := tendsto_measure_iInter_atTop (μ := lawZ d') (fun m => (hsm m).nullMeasurableSet)
              hanti ⟨0, measure_ne_top _ _⟩
            have hI : (⋂ m, s m) = ∅ := by
              ext q; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
              exact hempty q
            rw [hI, measure_empty] at ht
            obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 ht
              (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε))
            exact ⟨m₀, fun m hm => ENNReal.toReal_le_of_le_ofReal hε.le (hm₀ m hm)⟩
          obtain ⟨mU, hmU⟩ := hlim (fun m => {q | (m : ℝ) < M.X q.1 q.2})
            (fun m => measurableSet_lt measurable_const hB4X)
            (fun a b hab q hq => by
              have : (a : ℝ) ≤ b := by exact_mod_cast hab
              simp only [Set.mem_setOf_eq] at hq ⊢; linarith)
            (fun q => ⟨⌈M.X q.1 q.2⌉₊, fun h => by
              have := Nat.le_ceil (M.X q.1 q.2); simp only [Set.mem_setOf_eq] at h; linarith⟩)
            (δ * (1 - α) / 2) (by have := mul_pos hδ (sub_pos.2 hα1); linarith only [this])
          obtain ⟨mL, hmL⟩ := hlim (fun m => {q | M.X q.1 q.2 ≤ -(m : ℝ)})
            (fun m => measurableSet_le hB4X measurable_const)
            (fun a b hab q hq => by
              have : (a : ℝ) ≤ b := by exact_mod_cast hab
              simp only [Set.mem_setOf_eq] at hq ⊢; linarith)
            (fun q => ⟨⌈-M.X q.1 q.2⌉₊ + 1, fun h => by
              have := Nat.le_ceil (-M.X q.1 q.2); simp only [Set.mem_setOf_eq] at h
              push_cast at h; linarith⟩)
            (δ * α / 2) (by have := mul_pos hδ hα0; linarith only [this])
          refine ⟨(max mU mL : ℕ), fun n => ?_⟩
          set R : ℝ := ((max mU mL : ℕ) : ℝ) with hRdef
          have hR0 : 0 ≤ R := Nat.cast_nonneg _
          have hU := hmU (max mU mL) (le_max_left _ _)
          have hL := hmL (max mU mL) (le_max_right _ _)
          rw [← hRdef] at hU hL
          rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le, ← measureReal_def]
          by_cases hn : 0 < n
          swap
          · have : {ω | R < |vTilde M Z1 α n ω|} = ∅ := by
              ext ω; simp only [vTilde, dif_neg hn, abs_zero, Set.mem_setOf_eq,
                Set.mem_empty_iff_false, iff_false, not_lt]; exact hR0
            rw [this, measureReal_empty]; exact hδ.le
          set k : Fin n := CoVaRMC.Batching.rankIdx α n hn with hk
          have hkval : (k : ℕ) = min (⌈α * n⌉₊ - 1) (n - 1) := rfl
          have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
          have hceil1 : 1 ≤ ⌈α * n⌉₊ := Nat.one_le_iff_ne_zero.2 (by
            rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
          have hceiln : ⌈α * n⌉₊ ≤ n := Nat.ceil_le.2 (by have := mul_le_mul_of_nonneg_right hα1.le hnpos.le; linarith only [this])
          have hkeq : (k : ℕ) + 1 = ⌈α * n⌉₊ := by rw [hkval]; omega
          have hklt : (k : ℝ) < α * n := by
            have h1 := Nat.ceil_lt_add_one (show 0 ≤ α * n by positivity)
            have h2 : ((k : ℕ) : ℝ) + 1 = (⌈α * n⌉₊ : ℝ) := by exact_mod_cast hkeq
            linarith
          have hkge : α * n ≤ (k : ℝ) + 1 := by
            have h2 : ((k : ℕ) : ℝ) + 1 = (⌈α * n⌉₊ : ℝ) := by exact_mod_cast hkeq
            rw [h2]; exact Nat.le_ceil _
          have hV : ∀ ω, vTilde M Z1 α n ω =
              ImpactInvesting.Portfolio.orderStat (fun i : Fin n => M.X (Z1 i ω).1 (Z1 i ω).2) k := by
            intro ω; simp only [vTilde, dif_pos hn]; rfl
          have hsubU : {ω | R < vTilde M Z1 α n ω} ⊆ {ω | (1 - α) * n ≤
              ((Finset.univ.filter (fun j : Fin n => Z1 j ω ∈ {q | R < M.X q.1 q.2})).card : ℝ)} := by
            intro ω hω
            simp only [Set.mem_setOf_eq, hV] at hω ⊢
            have h1 : ¬ ((k : ℕ) < (Finset.univ.filter
                (fun j : Fin n => M.X (Z1 j ω).1 (Z1 j ω).2 ≤ R)).card) := by
              rw [← hB4card]; exact not_le.2 hω
            have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (fun j : Fin n => M.X (Z1 j ω).1 (Z1 j ω).2 ≤ R)
            simp only [Finset.card_univ, Fintype.card_fin, not_le] at h2
            have h3 : (n : ℝ) ≤ (k : ℝ) + ((Finset.univ.filter
                (fun j : Fin n => R < M.X (Z1 j ω).1 (Z1 j ω).2)).card : ℝ) := by
              have : n ≤ (k : ℕ) + (Finset.univ.filter
                (fun j : Fin n => R < M.X (Z1 j ω).1 (Z1 j ω).2)).card := by omega
              exact_mod_cast this
            linarith only [h3, hklt]
          have hsubL : {ω | vTilde M Z1 α n ω < -R} ⊆ {ω | α * n ≤
              ((Finset.univ.filter (fun j : Fin n => Z1 j ω ∈ {q | M.X q.1 q.2 ≤ -R})).card : ℝ)} := by
            intro ω hω
            simp only [Set.mem_setOf_eq, hV] at hω ⊢
            have h1 := (hB4card _ _ k (-R)).1 hω.le
            have h3 : (k : ℝ) + 1 ≤ ((Finset.univ.filter
                (fun j : Fin n => M.X (Z1 j ω).1 (Z1 j ω).2 ≤ -R)).card : ℝ) := by
              exact_mod_cast h1
            linarith only [h3, hkge]
          have hsub : {ω | R < |vTilde M Z1 α n ω|} ⊆
              {ω | R < vTilde M Z1 α n ω} ∪ {ω | vTilde M Z1 α n ω < -R} := by
            intro ω hω
            simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
            rcases lt_abs.1 hω with h | h
            · exact Or.inl h
            · exact Or.inr (by linarith)
          have hMU := hmarkov n {q | R < M.X q.1 q.2} (measurableSet_lt measurable_const hB4X)
            ((1 - α) * n) (mul_pos (sub_pos.2 hα1) hnpos)
          have hML := hmarkov n {q | M.X q.1 q.2 ≤ -R} (measurableSet_le hB4X measurable_const)
            (α * n) (mul_pos hα0 hnpos)
          have e1 : (n : ℝ) * (lawZ d').real {q | R < M.X q.1 q.2} / ((1 - α) * n) ≤ δ / 2 := by
            rw [div_le_iff₀ (mul_pos (sub_pos.2 hα1) hnpos)]
            have := mul_le_mul_of_nonneg_left hU hnpos.le
            linarith only [this]
          have e2 : (n : ℝ) * (lawZ d').real {q | M.X q.1 q.2 ≤ -R} / (α * n) ≤ δ / 2 := by
            rw [div_le_iff₀ (mul_pos hα0 hnpos)]
            have := mul_le_mul_of_nonneg_left hL hnpos.le
            linarith only [this]
          calc P.real {ω | R < |vTilde M Z1 α n ω|}
              ≤ P.real ({ω | R < vTilde M Z1 α n ω} ∪ {ω | vTilde M Z1 α n ω < -R}) :=
                measureReal_mono hsub
            _ ≤ P.real {ω | R < vTilde M Z1 α n ω} + P.real {ω | vTilde M Z1 α n ω < -R} :=
                measureReal_union_le _ _
            _ ≤ δ / 2 + δ / 2 := by
                gcongr
                · exact (measureReal_mono hsubU).trans (hMU.trans e1)
                · exact (measureReal_mono hsubL).trans (hML.trans e2)
            _ = δ := by ring
        -- B5: independence of the two stages
        have hWm : ∀ N : ℕ, Measurable (fun ω (k : Fin N) => W2 k ω) := fun N =>
          measurable_pi_lambda _ (fun k => (hS.1 k).snd)
        have hAB : ∀ L : ℕ, P.map (fun ω => ((fun i : Fin L => Z1 i ω), (fun i : Fin L => W2 i ω))) =
            (Measure.pi (fun _ : Fin L => lawZ d')).prod (Measure.pi (fun _ : Fin L => stdW d')) := by
          clear hVmG hWm
          intro L
          haveI : IsProbabilityMeasure (lawZ d') := by unfold lawZ; infer_instance
          have hind' : iIndepFun (fun (i : Fin L) ω => (Z1 i ω, W2 i ω)) P :=
            hS.2.1.precomp Fin.val_injective
          have hU : P.map (fun ω (i : Fin L) => (Z1 i ω, W2 i ω)) =
              Measure.pi (fun _ : Fin L => (lawZ d').prod (stdW d')) := by
            rw [(iIndepFun_iff_map_fun_eq_pi_map (f := fun (i : Fin L) ω => (Z1 i ω, W2 i ω)) (fun i => (hS.1 i).aemeasurable)).1 hind']
            congr 1; funext i; exact hS.2.2 i
          have hUm : Measurable (fun ω (i : Fin L) => (Z1 i ω, W2 i ω)) :=
            measurable_pi_lambda _ (fun i => hS.1 i)
          have := (measurePreserving_arrowProdEquivProdArrow ((Fin d' → ℝ) × ℝ) (Fin d' → ℝ) (Fin L)
            (fun _ => lawZ d') (fun _ => stdW d')).map_eq
          rw [← this, ← hU, Measure.map_map (MeasurableEquiv.measurable _) hUm]
          rfl
        have hlawW : ∀ N : ℕ, P.map (fun ω (k : Fin N) => W2 k ω) = Measure.pi (fun _ => stdW d') := by
          clear hVmG
          intro N
          haveI : IsProbabilityMeasure (lawZ d') := by unfold lawZ; infer_instance
          have h1 := congrArg (fun μ => μ.map Prod.snd) (hAB N)
          have hAm : Measurable (fun ω (i : Fin N) => Z1 i ω) :=
            measurable_pi_lambda _ (fun k => (hS.1 k).fst)
          rw [Measure.map_map measurable_snd (hAm.prodMk (hWm N))] at h1
          rw [Measure.map_snd_prod, measure_univ, one_smul] at h1
          exact h1
        have hind : ∀ n N : ℕ, IndepFun (vTilde M Z1 α n) (fun ω (k : Fin N) => W2 k ω) P := by
          intro n N
          haveI : IsProbabilityMeasure (lawZ d') := by unfold lawZ; infer_instance
          have hAm : Measurable (fun ω (i : Fin (n + N)) => Z1 i ω) :=
            measurable_pi_lambda _ (fun k => (hS.1 k).fst)
          have hBm : Measurable (fun ω (i : Fin (n + N)) => W2 i ω) := hWm (n + N)
          have hIAB : IndepFun (fun ω (i : Fin (n + N)) => Z1 i ω) (fun ω (i : Fin (n + N)) => W2 i ω) P := by
            rw [indepFun_iff_map_prod_eq_prod_map_map hAm.aemeasurable hBm.aemeasurable, hAB]
            congr 1
            · have h1 := congrArg (fun μ => μ.map Prod.fst) (hAB (n + N))
              rw [Measure.map_map measurable_fst (hAm.prodMk hBm), Measure.map_fst_prod, measure_univ,
                one_smul] at h1
              exact h1.symm
            · exact (hlawW (n + N)).symm
          let Z' : ℕ → (Fin (n + N) → (Fin d' → ℝ) × ℝ) → (Fin d' → ℝ) × ℝ :=
            fun i a => if h : i < n + N then a ⟨i, h⟩ else 0
          have hZ' : ∀ i, Measurable (Z' i) := by
            intro i
            by_cases h : i < n + N
            · simp only [Z', h, dif_pos]; exact measurable_pi_apply _
            · simp only [Z', h, dif_neg, not_false_eq_true]; exact measurable_const
          have hG := hVmG _ Z' hZ' n
          have hH : Measurable (fun (b : Fin (n + N) → Fin d' → ℝ) (k : Fin N) =>
              b (Fin.castLE (by omega) k)) := measurable_pi_lambda _ (fun k => measurable_pi_apply _)
          have h := hIAB.comp hG hH
          have e : vTilde M Z1 α n = vTilde M Z' α n ∘ (fun ω (i : Fin (n + N)) => Z1 i ω) := by
            funext ω
            simp only [Function.comp, vTilde]
            split_ifs with hn
            · congr 1
              funext i
              have : (i : ℕ) < n + N := by omega
              simp only [Z', this, dif_pos]
            · rfl
          rw [e]
          exact h
        -- B6: assembly
        have key : ∀ (f : ℝ → (Fin d' → ℝ) → ℝ), Measurable (fun p : ℝ × (Fin d' → ℝ) => f p.1 p.2) →
            (∀ x w, 0 ≤ f x w) → (∀ x, Integrable (f x) (stdW d')) →
            (∀ x T, 0 < T → ∫ w, max (f x w - T) 0 ∂(stdW d') ≤ ∫ w, max (M.Qx x w - T) 0 ∂(stdW d')) →
            TendstoInMeasure P (fun ν ω => (n2 ν : ℝ)⁻¹ * ∑ k ∈ Finset.range (n2 ν),
                f (vTilde M Z1 α (n1 ν) ω) (W2 k ω)
              - ∫ w, f (vTilde M Z1 α (n1 ν) ω) w ∂(stdW d')) atTop (fun _ => 0) := by
          intro f hfm hf0 hfi hftail
          rw [tendstoInMeasure_iff_dist]
          intro ε hε
          rw [ENNReal.tendsto_nhds_zero]
          intro δ' hδ'
          obtain ⟨r, -, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ'
          have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
          set δ := r / 2 with hδdef
          have hδ : 0 < δ := by rw [hδdef]; linarith only [hr]
          obtain ⟨R, hR⟩ := htight δ hδ
          obtain ⟨T, hT, hTx⟩ := hUI R (δ * ε / 8) (by have := mul_pos hδ hε; linarith only [this])
          obtain ⟨N0, hN0⟩ := exists_nat_gt (8 * T ^ 2 / (ε ^ 2 * δ))
          filter_upwards [hn2.eventually_ge_atTop (N0 + 1)] with ν hν
          refine le_trans ?_ hrδ.le
          -- the measurable integral map
          have hEm : Measurable (fun x => ∫ w, f x w ∂(stdW d')) :=
            (hfm.stronglyMeasurable.integral_prod_right' (ν := stdW d')).measurable
          set N := n2 ν with hNdef
          set n := n1 ν with hndef
          have hNpos : 0 < N := by omega
          let S : Set (ℝ × (Fin N → Fin d' → ℝ)) :=
            {p | ε ≤ |(N : ℝ)⁻¹ * ∑ k, f p.1 (p.2 k) - ∫ w, f p.1 w ∂(stdW d')|}
          have hSm : MeasurableSet S := by
            refine measurableSet_le measurable_const ?_
            refine Measurable.abs (Measurable.sub (Measurable.const_mul ?_ _) (hEm.comp measurable_fst))
            refine Finset.measurable_sum _ fun k _ => ?_
            exact hfm.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
          have hset : {ω | ε ≤ dist ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
                f (vTilde M Z1 α n ω) (W2 k ω) - ∫ w, f (vTilde M Z1 α n ω) w ∂(stdW d')) 0}
              = (fun ω => (vTilde M Z1 α n ω, fun k : Fin N => W2 k ω)) ⁻¹' S := by
            ext ω
            simp only [Set.mem_setOf_eq, Set.mem_preimage, S, Real.dist_eq, sub_zero]
            rw [Finset.sum_range (fun k => f (vTilde M Z1 α n ω) (W2 k ω))]
          rw [hset, ← Measure.map_apply ((hVm n).prodMk (hWm N)) hSm,
            (indepFun_iff_map_prod_eq_prod_map_map (hVm n).aemeasurable (hWm N).aemeasurable).mp
              (hind n N), hlawW N, Measure.prod_apply hSm]
          -- bound the integrand
          have hbd : ∀ x, (Measure.pi (fun _ : Fin N => stdW d')) (Prod.mk x ⁻¹' S) ≤
              Set.indicator {x : ℝ | R < |x|} (fun _ => (1 : ENNReal)) x + ENNReal.ofReal δ := by
            intro x
            by_cases hx : R < |x|
            · rw [Set.indicator_of_mem (show x ∈ {x : ℝ | R < |x|} from hx)]
              exact le_trans prob_le_one le_self_add
            · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ | R < |x|} from hx), zero_add]
              refine le_trans (hWLLN f hfm hf0 hfi x T ε N hT hε hNpos) (ENNReal.ofReal_le_ofReal ?_)
              have h1 : ∫ w, max (f x w - T) 0 ∂(stdW d') ≤ δ * ε / 8 :=
                le_trans (hftail x T hT) (hTx x (not_lt.mp hx))
              have h2 : 4 * (∫ w, max (f x w - T) 0 ∂(stdW d')) / ε ≤ δ / 2 := by
                rw [div_le_iff₀ hε]; linarith only [h1]
              have hNr : (N0 : ℝ) + 1 ≤ N := by exact_mod_cast hν
              have hNr' : 8 * T ^ 2 / (ε ^ 2 * δ) < N := by linarith only [hN0, hNr]
              have hε2 : 0 < ε ^ 2 * δ := mul_pos (pow_pos hε 2) hδ
              have hN' : (0 : ℝ) < N := by exact_mod_cast hNpos
              have h3 : 4 * T ^ 2 / (N * ε ^ 2) ≤ δ / 2 := by
                rw [div_lt_iff₀ hε2] at hNr'
                rw [div_le_iff₀ (mul_pos hN' (pow_pos hε 2))]
                linarith only [hNr']
              linarith only [h2, h3]
          calc ∫⁻ x, (Measure.pi (fun _ : Fin N => stdW d')) (Prod.mk x ⁻¹' S)
                  ∂(P.map (vTilde M Z1 α n))
              ≤ ∫⁻ x, (Set.indicator {x : ℝ | R < |x|} (fun _ => (1 : ENNReal)) x + ENNReal.ofReal δ)
                  ∂(P.map (vTilde M Z1 α n)) := lintegral_mono hbd
            _ = (P.map (vTilde M Z1 α n)) {x : ℝ | R < |x|} + ENNReal.ofReal δ := by
                have hm : MeasurableSet {x : ℝ | R < |x|} := measurableSet_lt measurable_const measurable_abs
                haveI : IsProbabilityMeasure (P.map (vTilde M Z1 α n)) :=
                  Measure.isProbabilityMeasure_map (hVm n).aemeasurable
                rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hm, one_mul, lintegral_const,
                  measure_univ, mul_one]
            _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := by
                gcongr
                rw [Measure.map_apply (hVm n) (measurableSet_lt measurable_const measurable_abs)]
                exact hR n
            _ = ENNReal.ofReal r := by
                rw [← ENNReal.ofReal_add hδ.le hδ.le]; congr 1; rw [hδdef]; ring
        have hinty : ∀ x, Integrable (M.Qy y x) (stdW d') := fun x =>
          (hA2Qx x).mono' (hQym.comp measurable_prodMk_left).aestronglyMeasurable
            (Filter.Eventually.of_forall fun w => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hQy0 x w)]; exact hQyle x w)
        have htaily : ∀ x T, 0 < T → ∫ w, max (M.Qy y x w - T) 0 ∂(stdW d') ≤
            ∫ w, max (M.Qx x w - T) 0 ∂(stdW d') := by
          intro x T _
          refine integral_mono ((hinty x).sub (integrable_const T)).pos_part
            ((hA2Qx x).sub (integrable_const T)).pos_part fun w => ?_
          exact max_le_max (by linarith [hQyle x w]) le_rfl
        unfold EQy EQ
        exact ⟨key (fun x w => M.Qy y x w) hQym hQy0 hinty htaily,
          key M.Qx hQxm hQx0 hA2Qx (fun _ _ _ => le_rfl)⟩
      -- generic continuous-mapping lemma for convergence in measure to constants
      have hcomb : ∀ (F A B : ℕ → Ω → ℝ) (a b : ℝ) (g : ℝ → ℝ → ℝ),
          ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) (a, b) →
          (∀ ν ω, F ν ω = g (A ν ω) (B ν ω)) →
          TendstoInMeasure P A atTop (fun _ => a) → TendstoInMeasure P B atTop (fun _ => b) →
          TendstoInMeasure P F atTop (fun _ => g a b) := by
        intro F A B a b g hg hF hA hB
        rw [tendstoInMeasure_iff_dist] at hA hB ⊢
        intro ε hε
        obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp hg ε hε
        have hsub : ∀ ν, {ω | ε ≤ dist (F ν ω) (g a b)} ⊆
            {ω | δ ≤ dist (A ν ω) a} ∪ {ω | δ ≤ dist (B ν ω) b} := by
          intro ν ω hω
          by_contra hcon
          simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hcon
          have h1 : dist (A ν ω, B ν ω) (a, b) < δ := by
            rw [Prod.dist_eq]; exact max_lt hcon.1 hcon.2
          have h2 := hδg h1
          simp only [Set.mem_setOf_eq] at hω
          rw [hF] at hω
          exact absurd h2 (not_lt.mpr hω)
        have hlim : Tendsto (fun ν => P {ω | δ ≤ dist (A ν ω) a} + P {ω | δ ≤ dist (B ν ω) b})
            atTop (𝓝 0) := by
          simpa using (hA δ hδ).add (hB δ hδ)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
          (fun ν => bot_le) (fun ν => ?_)
        exact (measure_mono (hsub ν)).trans (measure_union_le _ _)
      -- continuity transfer through vTilde
      have hctrans : ∀ (h : ℝ → ℝ), ContinuousAt h v →
          TendstoInMeasure P (fun ν ω => h (vTilde M Z1 α (n1 ν) ω)) atTop (fun _ => h v) := by
        intro h hh
        rw [tendstoInMeasure_iff_dist]
        intro ε hε
        obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.mp hh ε hε
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (CONS δ hδ)
          (fun ν => bot_le) (fun ν => measure_mono ?_)
        intro ω hω
        simp only [Set.mem_setOf_eq] at hω ⊢
        by_contra hcon
        push_neg at hcon
        have := hδh (x := vTilde M Z1 α (n1 ν) ω) (by rw [Real.dist_eq]; exact hcon)
        exact absurd this (not_lt.mpr hω)
      obtain ⟨-, -, hEQd, -, hEQyd⟩ := hA2
      have hnum := hcomb (fun ν ω => (n2 ν : ℝ)⁻¹ * ∑ k ∈ Finset.range (n2 ν), M.Qy y (vTilde M Z1 α (n1 ν) ω) (W2 k ω)) _ _ 0 (EQy M y v) (fun a b => a + b) (by fun_prop)
        (fun ν ω => by ring) L7.1 (hctrans _ ((hEQyd y hy).1 v).continuousAt)
      have hden := hcomb (fun ν ω => (n2 ν : ℝ)⁻¹ * ∑ k ∈ Finset.range (n2 ν), M.Qx (vTilde M Z1 α (n1 ν) ω) (W2 k ω)) _ _ 0 (EQ M v) (fun a b => a + b) (by fun_prop)
        (fun ν ω => by ring) L7.2 (hctrans _ (hEQd v).continuousAt)
      simp only [zero_add] at hnum hden
      have hfin := hcomb (fun ν ω => Ftilde M W2 (n2 ν) y (vTilde M Z1 α (n1 ν) ω) ω) _ _
        (EQy M y v) (EQ M v) (fun a b => a / b)
        (by
          apply ContinuousAt.div (by fun_prop) (by fun_prop)
          exact IDENT.1.ne')
        (fun ν ω => rfl) hnum hden
      rw [IDENT.2] at hfin
      exact hfin
