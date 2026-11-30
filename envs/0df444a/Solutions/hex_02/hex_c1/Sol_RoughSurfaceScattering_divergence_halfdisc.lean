-- Prove2me | solution 1 for RoughSurfaceScattering.divergence_halfdisc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T15:18:07.966797+00:00
-- url     : https://prove2.me/submissions/d1350346-8604-4a64-88eb-20a49e15eb62

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering



noncomputable def eθ (θ : ℝ) : R2 := pt (Real.cos θ) (Real.sin θ)
noncomputable def eθp (θ : ℝ) : R2 := pt (-Real.sin θ) (Real.cos θ)
noncomputable def Gp (p : R2) (ρ θ : ℝ) : R2 := p + ρ • eθ θ

lemma pt_lin (a b : ℝ) : pt a b = a • pt 1 0 + b • pt 0 1 := by
  ext i; fin_cases i <;> simp [pt]

lemma Gp_eq (p : R2) (ρ θ : ℝ) : Gp p ρ θ = p + pt (ρ * Real.cos θ) (ρ * Real.sin θ) := by
  simp only [Gp, eθ]; congr 1; ext i; fin_cases i <;> simp [pt]

lemma hasDerivAt_eθ (θ : ℝ) : HasDerivAt eθ (eθp θ) θ := by
  have e : eθ = fun θ => Real.cos θ • pt 1 0 + Real.sin θ • pt 0 1 := by
    funext θ; rw [eθ, pt_lin (Real.cos θ) (Real.sin θ)]
  rw [e, eθp, pt_lin (-Real.sin θ) (Real.cos θ)]
  have := ((Real.hasDerivAt_cos θ).smul_const (pt 1 0 : R2)).add
    ((Real.hasDerivAt_sin θ).smul_const (pt 0 1 : R2))
  exact this

lemma clm_eθ (L : R2 →L[ℝ] ℂ) (θ : ℝ) :
    L (eθ θ) = Real.cos θ • L (pt 1 0) + Real.sin θ • L (pt 0 1) := by
  rw [eθ, pt_lin (Real.cos θ) (Real.sin θ), map_add, map_smul, map_smul]

lemma clm_eθp (L : R2 →L[ℝ] ℂ) (θ : ℝ) :
    L (eθp θ) = (-Real.sin θ) • L (pt 1 0) + Real.cos θ • L (pt 0 1) := by
  rw [eθp, pt_lin (-Real.sin θ) (Real.cos θ), map_add, map_smul, map_smul]

/-- radial and angular components -/
noncomputable def Frad (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ) : ℂ :=
  Real.cos θ • P (Gp p ρ θ) + Real.sin θ • Q (Gp p ρ θ)
noncomputable def Fang (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ) : ℂ :=
  (-Real.sin θ) • P (Gp p ρ θ) + Real.cos θ • Q (Gp p ρ θ)
noncomputable def dRad (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ) : ℂ :=
  Frad P Q p ρ θ + ρ • (Real.cos θ • fderiv ℝ P (Gp p ρ θ) (eθ θ) +
    Real.sin θ • fderiv ℝ Q (Gp p ρ θ) (eθ θ))
noncomputable def dAng (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ) : ℂ :=
  (-Real.cos θ) • P (Gp p ρ θ) + (-Real.sin θ) • Q (Gp p ρ θ) +
    ((-Real.sin θ) • fderiv ℝ P (Gp p ρ θ) (ρ • eθp θ) +
      Real.cos θ • fderiv ℝ Q (Gp p ρ θ) (ρ • eθp θ))

lemma dRad_add_dAng (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ) :
    dRad P Q p ρ θ + dAng P Q p ρ θ =
      ρ • (fderiv ℝ P (Gp p ρ θ) (pt 1 0) + fderiv ℝ Q (Gp p ρ θ) (pt 0 1)) := by
  simp only [dRad, dAng, Frad, map_smul, clm_eθ, clm_eθp, Complex.real_smul]
  have hc : Complex.sin θ ^ 2 + Complex.cos θ ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  push_cast
  linear_combination (↑ρ * (fderiv ℝ P (Gp p ρ θ) (pt 1 0) + fderiv ℝ Q (Gp p ρ θ) (pt 0 1))) * hc

lemma hasDerivAt_rad (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ)
    (hP : DifferentiableAt ℝ P (Gp p ρ θ)) (hQ : DifferentiableAt ℝ Q (Gp p ρ θ)) :
    HasDerivAt (fun ρ => ρ • Frad P Q p ρ θ) (dRad P Q p ρ θ) ρ := by
  have hG : HasDerivAt (fun ρ => Gp p ρ θ) (eθ θ) ρ := by
    have := ((hasDerivAt_id ρ).smul_const (eθ θ)).const_add p
    simpa [Gp] using this
  have h1 := (hP.hasFDerivAt.comp_hasDerivAt ρ hG).const_smul (Real.cos θ)
  have h2 := (hQ.hasFDerivAt.comp_hasDerivAt ρ hG).const_smul (Real.sin θ)
  have h3 := (hasDerivAt_id ρ).smul (h1.add h2)
  refine h3.congr_deriv ?_
  simp only [dRad, Frad, id, one_smul, Function.comp_def, Pi.add_apply, Pi.smul_apply]
  abel

lemma hasDerivAt_ang (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ)
    (hP : DifferentiableAt ℝ P (Gp p ρ θ)) (hQ : DifferentiableAt ℝ Q (Gp p ρ θ)) :
    HasDerivAt (fun θ => Fang P Q p ρ θ) (dAng P Q p ρ θ) θ := by
  have hG : HasDerivAt (fun θ => Gp p ρ θ) (ρ • eθp θ) θ := by
    have := ((hasDerivAt_eθ θ).const_smul ρ).const_add p
    simpa [Gp] using this
  have h1 := (Real.hasDerivAt_sin θ).neg.smul (hP.hasFDerivAt.comp_hasDerivAt θ hG)
  have h2 := (Real.hasDerivAt_cos θ).smul (hQ.hasFDerivAt.comp_hasDerivAt θ hG)
  refine (h1.add h2).congr_deriv ?_
  simp only [dAng, Function.comp_def, neg_smul, Pi.neg_apply]
  abel

lemma continuous_eθ : Continuous eθ := by
  have : eθ = fun θ => Real.cos θ • pt 1 0 + Real.sin θ • pt 0 1 := by
    funext θ; rw [eθ, pt_lin (Real.cos θ) (Real.sin θ)]
  rw [this]; fun_prop

lemma continuous_eθp : Continuous eθp := by
  have : eθp = fun θ => (-Real.sin θ) • pt 1 0 + Real.cos θ • pt 0 1 := by
    funext θ; rw [eθp, pt_lin (-Real.sin θ) (Real.cos θ)]
  rw [this]; fun_prop

lemma continuous_Gp (p : R2) : Continuous fun q : ℝ × ℝ => Gp p q.1 q.2 := by
  unfold Gp
  exact continuous_const.add (continuous_fst.smul (continuous_eθ.comp continuous_snd))

section box
variable (P Q : R2 → ℂ) (p : R2) (U : Set R2) (hU : IsOpen U)
  (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
  (K : Set (ℝ × ℝ)) (hK : ∀ q ∈ K, Gp p q.1 q.2 ∈ U)
include hU hP hQ hK

lemma cont_dRad : ContinuousOn (fun q : ℝ × ℝ => dRad P Q p q.1 q.2) K := by
  have hG := (continuous_Gp p).continuousOn (s := K)
  have cP := hP.continuousOn.comp hG hK
  have cQ := hQ.continuousOn.comp hG hK
  have dP := ((hP.continuousOn_fderiv_of_isOpen hU le_rfl).comp hG hK).clm_apply
    (continuous_eθ.comp continuous_snd).continuousOn
  have dQ := ((hQ.continuousOn_fderiv_of_isOpen hU le_rfl).comp hG hK).clm_apply
    (continuous_eθ.comp continuous_snd).continuousOn
  have cc : ContinuousOn (fun q : ℝ × ℝ => Real.cos q.2) K := by fun_prop
  have cs : ContinuousOn (fun q : ℝ × ℝ => Real.sin q.2) K := by fun_prop
  have c1 : ContinuousOn (fun q : ℝ × ℝ => q.1) K := by fun_prop
  unfold dRad Frad
  exact ((cc.smul cP).add (cs.smul cQ)).add (c1.smul ((cc.smul dP).add (cs.smul dQ)))

lemma cont_dAng : ContinuousOn (fun q : ℝ × ℝ => dAng P Q p q.1 q.2) K := by
  have hG := (continuous_Gp p).continuousOn (s := K)
  have cP := hP.continuousOn.comp hG hK
  have cQ := hQ.continuousOn.comp hG hK
  have he : ContinuousOn (fun q : ℝ × ℝ => q.1 • eθp q.2) K :=
    (continuous_fst.smul (continuous_eθp.comp continuous_snd)).continuousOn
  have dP := ((hP.continuousOn_fderiv_of_isOpen hU le_rfl).comp hG hK).clm_apply he
  have dQ := ((hQ.continuousOn_fderiv_of_isOpen hU le_rfl).comp hG hK).clm_apply he
  have cc : ContinuousOn (fun q : ℝ × ℝ => Real.cos q.2) K := by fun_prop
  have cs : ContinuousOn (fun q : ℝ × ℝ => Real.sin q.2) K := by fun_prop
  unfold dAng
  exact ((cc.neg.smul cP).add (cs.neg.smul cQ)).add ((cs.neg.smul dP).add (cc.smul dQ))

lemma cont_Frad : ContinuousOn (fun q : ℝ × ℝ => Frad P Q p q.1 q.2) K := by
  have hG := (continuous_Gp p).continuousOn (s := K)
  have cP := hP.continuousOn.comp hG hK
  have cQ := hQ.continuousOn.comp hG hK
  have cc : ContinuousOn (fun q : ℝ × ℝ => Real.cos q.2) K := by fun_prop
  have cs : ContinuousOn (fun q : ℝ × ℝ => Real.sin q.2) K := by fun_prop
  unfold Frad
  exact (cc.smul cP).add (cs.smul cQ)

lemma cont_Fang : ContinuousOn (fun q : ℝ × ℝ => Fang P Q p q.1 q.2) K := by
  have hG := (continuous_Gp p).continuousOn (s := K)
  have cP := hP.continuousOn.comp hG hK
  have cQ := hQ.continuousOn.comp hG hK
  have cc : ContinuousOn (fun q : ℝ × ℝ => Real.cos q.2) K := by fun_prop
  have cs : ContinuousOn (fun q : ℝ × ℝ => Real.sin q.2) K := by fun_prop
  unfold Fang
  exact (cs.neg.smul cP).add (cc.smul cQ)
end box

lemma polar_box (P Q : R2 → ℂ) (p : R2) (U : Set R2) (hU : IsOpen U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) (a b α β : ℝ) (hab : a ≤ b) (hαβ : α ≤ β)
    (hK : ∀ q ∈ Icc a b ×ˢ Icc α β, Gp p q.1 q.2 ∈ U) :
    ∫ q in Icc a b ×ˢ Icc α β,
        q.1 • (fderiv ℝ P (Gp p q.1 q.2) (pt 1 0) + fderiv ℝ Q (Gp p q.1 q.2) (pt 0 1)) =
      (∫ θ in α..β, (b • Frad P Q p b θ - a • Frad P Q p a θ)) +
        ∫ ρ in a..b, (Fang P Q p ρ β - Fang P Q p ρ α) := by
  set K := Icc a b ×ˢ Icc α β with hKdef
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have cR := cont_dRad P Q p U hU hP hQ K hK
  have cA := cont_dAng P Q p U hU hP hQ K hK
  have dP : ∀ q ∈ K, DifferentiableAt ℝ P (Gp p q.1 q.2) := fun q hq =>
    (hP.differentiableOn (by norm_num) _ (hK q hq)).differentiableAt (hU.mem_nhds (hK q hq))
  have dQ : ∀ q ∈ K, DifferentiableAt ℝ Q (Gp p q.1 q.2) := fun q hq =>
    (hQ.differentiableOn (by norm_num) _ (hK q hq)).differentiableAt (hU.mem_nhds (hK q hq))
  have hsplit : ∀ q : ℝ × ℝ,
      q.1 • (fderiv ℝ P (Gp p q.1 q.2) (pt 1 0) + fderiv ℝ Q (Gp p q.1 q.2) (pt 0 1)) =
        dRad P Q p q.1 q.2 + dAng P Q p q.1 q.2 := fun q => (dRad_add_dAng P Q p q.1 q.2).symm
  simp_rw [hsplit]
  rw [integral_add (cR.integrableOn_compact hKc) (cA.integrableOn_compact hKc)]
  congr 1
  · -- radial part: θ outer
    rw [hKdef, Measure.volume_eq_prod, ← setIntegral_prod_swap (Icc a b) (Icc α β)]
    have hint : IntegrableOn (fun z : ℝ × ℝ => dRad P Q p z.swap.1 z.swap.2)
        (Icc α β ×ˢ Icc a b) := by
      refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
      refine cR.comp continuous_swap.continuousOn ?_
      intro z hz; exact ⟨hz.2, hz.1⟩
    rw [setIntegral_prod _ hint, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hαβ]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le hαβ] at hθ
    simp only [Prod.swap_prod_mk]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ρ => ρ • Frad P Q p ρ θ)
      (fun ρ hρ => ?_) ?_
    · rw [uIcc_of_le hab] at hρ
      exact hasDerivAt_rad P Q p ρ θ (dP (ρ, θ) ⟨hρ, hθ⟩) (dQ (ρ, θ) ⟨hρ, hθ⟩)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      have hm : MapsTo (fun ρ : ℝ => (ρ, θ)) (Icc a b) K := fun ρ hρ => ⟨hρ, hθ⟩
      have := cR.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const)) hm
      exact this
  · -- angular part: ρ outer
    have hint : IntegrableOn (fun z : ℝ × ℝ => dAng P Q p z.1 z.2) K := cA.integrableOn_compact hKc
    rw [hKdef, Measure.volume_eq_prod] at *
    rw [setIntegral_prod _ hint, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_congr fun ρ hρ => ?_
    rw [uIcc_of_le hab] at hρ
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hαβ]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => Fang P Q p ρ θ)
      (fun θ hθ => ?_) ?_
    · rw [uIcc_of_le hαβ] at hθ
      exact hasDerivAt_ang P Q p ρ θ (dP (ρ, θ) ⟨hρ, hθ⟩) (dQ (ρ, θ) ⟨hρ, hθ⟩)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hαβ]
      have hm : MapsTo (fun θ : ℝ => (ρ, θ)) (Icc α β) K := fun θ hθ => ⟨hρ, hθ⟩
      have := cA.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id)) hm
      exact this

lemma integral_R2_polar (f : R2 → ℂ) (p : R2) :
    ∫ y, f y = ∫ q in polarCoord.target, q.1 • f (Gp p q.1 q.2) := by
  set E : R2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hE : MeasurePreserving E volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have hEs : ∀ z : ℝ × ℝ, E.symm z = pt z.1 z.2 := by
    intro z; ext i; fin_cases i <;> rfl
  rw [← integral_add_left_eq_self (μ := volume) f p]
  rw [← hE.symm.integral_comp' (fun y => f (p + y)), ← integral_comp_polarCoord_symm]
  refine setIntegral_congr_fun (by exact polarCoord.open_target.measurableSet) fun q _ => ?_
  simp only [hEs, polarCoord, OpenPartialHomeomorph.mk_coe_symm, PartialEquiv.coe_symm_mk, Gp, eθ]
  congr 2
  ext i; fin_cases i <;> simp [pt]

lemma norm_Gp_sub (p : R2) (ρ θ : ℝ) (hρ : 0 ≤ ρ) : ‖Gp p ρ θ - p‖ = ρ := by
  have h1 : ‖eθ θ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [eθ, pt, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  rw [Gp, add_sub_cancel_left, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_nonneg hρ]

lemma Gp_periodic (p : R2) (ρ θ : ℝ) : Gp p ρ (θ + 2 * Real.pi) = Gp p ρ θ := by
  simp [Gp, eθ, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma Frad_periodic (P Q : R2 → ℂ) (p : R2) (ρ : ℝ) :
    Function.Periodic (fun θ => Frad P Q p ρ θ) (2 * Real.pi) := by
  intro θ; simp [Frad, Gp_periodic, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- area integral over an annular sector region given by a set `A` whose polar image is a box -/
lemma area_polar (f : R2 → ℂ) (p : R2) (A : Set R2) (hA : MeasurableSet A) (a b α β : ℝ)
    (ha : 0 ≤ a) (hα : -Real.pi ≤ α) (hβ : β ≤ Real.pi)
    (hAq : ∀ q ∈ polarCoord.target, Gp p q.1 q.2 ∈ A ↔ q ∈ Ioo a b ×ˢ Ioo α β) :
    ∫ y in A, f y = ∫ q in Ioo a b ×ˢ Ioo α β, q.1 • f (Gp p q.1 q.2) := by
  rw [← integral_indicator hA, integral_R2_polar _ p]
  have hsub : Ioo a b ×ˢ Ioo α β ⊆ polarCoord.target := by
    rw [polarCoord_target]
    intro q hq
    exact ⟨lt_of_le_of_lt ha hq.1.1, ⟨lt_of_le_of_lt hα hq.2.1, lt_of_lt_of_le hq.2.2 hβ⟩⟩
  have hm : MeasurableSet (Ioo a b ×ˢ Ioo α β) := measurableSet_Ioo.prod measurableSet_Ioo
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (f := fun q : ℝ × ℝ => q.1 • A.indicator f (Gp p q.1 q.2))
    (polarCoord.open_target.measurableSet) hsub]
  · refine setIntegral_congr_fun hm fun q hq => ?_
    simp only [indicator_of_mem ((hAq q (hsub hq)).2 hq)]
  · intro q hq
    have : Gp p q.1 q.2 ∉ A := fun h => hq.2 ((hAq q hq.1).1 h)
    simp [indicator_of_notMem this]

lemma Frad_eq (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ) :
    ρ • Frad P Q p ρ θ =
      (Real.cos θ • P (p + pt (ρ * Real.cos θ) (ρ * Real.sin θ)) +
        Real.sin θ • Q (p + pt (ρ * Real.cos θ) (ρ * Real.sin θ))) * ρ := by
  rw [Frad, Gp_eq, Complex.real_smul, mul_comm]

theorem dann (x : R2) (a b : ℝ) (ha : 0 < a) (hab : a < b) (U : Set R2)
    (hU : IsOpen U) (hsub : {y : R2 | a ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ b} ⊆ U)
    (P Q : R2 → ℂ) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos ψ • P (x + pt (b * Real.cos ψ) (b * Real.sin ψ)) +
          Real.sin ψ • Q (x + pt (b * Real.cos ψ) (b * Real.sin ψ))) * b) -
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos ψ • P (x + pt (a * Real.cos ψ) (a * Real.sin ψ)) +
          Real.sin ψ • Q (x + pt (a * Real.cos ψ) (a * Real.sin ψ))) * a) =
      ∫ y in {y : R2 | a < ‖y - x‖ ∧ ‖y - x‖ < b},
        (fderiv ℝ P y (pt 1 0) + fderiv ℝ Q y (pt 0 1)) := by
  have hpi := Real.pi_pos
  have hAm : MeasurableSet {y : R2 | a < ‖y - x‖ ∧ ‖y - x‖ < b} :=
    show MeasurableSet ({y : R2 | a < ‖y - x‖} ∩ {y : R2 | ‖y - x‖ < b}) from
    ((isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)).measurableSet
  rw [area_polar _ x _ hAm a b (-Real.pi) Real.pi ha.le le_rfl le_rfl]
  swap
  · intro q hq
    rw [polarCoord_target] at hq
    simp only [mem_setOf_eq, norm_Gp_sub x q.1 q.2 hq.1.le, mem_prod, mem_Ioo]
    constructor
    · intro h; exact ⟨h, hq.2⟩
    · intro h; exact h.1
  have hK : ∀ q ∈ Icc a b ×ˢ Icc (-Real.pi) Real.pi, Gp x q.1 q.2 ∈ U := by
    intro q hq
    apply hsub
    simp only [mem_setOf_eq, norm_Gp_sub x q.1 q.2 (ha.le.trans hq.1.1)]
    exact hq.1
  have hae : (Ioo a b ×ˢ Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)) =ᵐ[volume]
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi : Set (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  rw [setIntegral_congr_set hae, polar_box P Q x U hU hP hQ a b (-Real.pi) Real.pi hab.le
    (by linarith) hK]
  have hang : ∫ ρ in a..b, (Fang P Q x ρ Real.pi - Fang P Q x ρ (-Real.pi)) = 0 := by
    have : ∀ ρ, Fang P Q x ρ Real.pi = Fang P Q x ρ (-Real.pi) := by
      intro ρ
      have h1 : Gp x ρ Real.pi = Gp x ρ (-Real.pi) := by
        have := Gp_periodic x ρ (-Real.pi)
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
        exact this
      simp [Fang, h1]
    simp [this]
  rw [hang, add_zero]
  have hper : Function.Periodic (fun θ => b • Frad P Q x b θ - a • Frad P Q x a θ) (2 * Real.pi) := by
    intro θ; simp only [Frad_periodic P Q x b θ, Frad_periodic P Q x a θ]
  have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h1
  rw [h1]
  have cF : ∀ ρ ∈ Icc a b, ContinuousOn (fun θ => ρ • Frad P Q x ρ θ) univ := by
    intro ρ hρ
    have hK1 : ∀ q ∈ ({ρ} ×ˢ univ : Set (ℝ × ℝ)), Gp x q.1 q.2 ∈ U := by
      intro q hq
      have hq1 : q.1 = ρ := hq.1
      apply hsub
      simp only [mem_setOf_eq, hq1, norm_Gp_sub x ρ q.2 (by linarith [hρ.1])]
      exact hρ
    have hc := cont_Frad P Q x U hU hP hQ _ hK1
    have hm : MapsTo (fun θ : ℝ => (ρ, θ)) univ ({ρ} ×ˢ univ) := fun θ _ => ⟨rfl, trivial⟩
    have := hc.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id)) hm
    exact (continuousOn_const (c := ρ)).smul this
  have iF : ∀ ρ ∈ Icc a b, IntervalIntegrable (fun θ => ρ • Frad P Q x ρ θ) volume 0 (2 * Real.pi) :=
    fun ρ hρ => ((cF ρ hρ).mono (subset_univ _)).intervalIntegrable
  rw [intervalIntegral.integral_sub (iF b ⟨hab.le, le_rfl⟩) (iF a ⟨le_rfl, hab.le⟩)]
  simp only [Frad_eq]

theorem solution (h R : ℝ) (hR : 0 < R) (U : Set R2) (hU : IsOpen U)
    (hsub : {y : R2 | ‖y - pt 0 h‖ ≤ R ∧ y 1 ≤ h} ⊆ U)
    (P Q : R2 → ℂ) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    (∫ t in (-R)..R, Q (pt t h)) +
      (∫ φ in (-Real.pi)..0,
        (Real.cos φ • P (pt (R * Real.cos φ) (h + R * Real.sin φ)) +
          Real.sin φ • Q (pt (R * Real.cos φ) (h + R * Real.sin φ))) * R) =
      ∫ y in {y : R2 | ‖y - pt 0 h‖ < R ∧ y 1 < h},
        (fderiv ℝ P y (pt 1 0) + fderiv ℝ Q y (pt 0 1)) := by
  have hpi := Real.pi_pos
  set c : R2 := pt 0 h with hc
  have hG1 : ∀ ρ θ, (Gp c ρ θ) 1 = h + ρ * Real.sin θ := by
    intro ρ θ; simp [Gp, eθ, c, pt]
  have hSm : MeasurableSet {y : R2 | ‖y - c‖ < R ∧ y 1 < h} :=
    show MeasurableSet ({y : R2 | ‖y - c‖ < R} ∩ {y : R2 | y 1 < h}) from
    ((isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous continuous_const)).measurableSet
  rw [area_polar _ c _ hSm 0 R (-Real.pi) 0 le_rfl le_rfl hpi.le]
  swap
  · intro q hq
    rw [polarCoord_target] at hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    simp only [mem_setOf_eq, norm_Gp_sub c q.1 q.2 (le_of_lt hq1), hG1, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      have hs : Real.sin q.2 < 0 := by
        by_contra hcon; push_neg at hcon; nlinarith [mul_nonneg (le_of_lt hq1) hcon]
      have : q.2 < 0 := by
        by_contra hcon; push_neg at hcon
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi hcon hq3.le]
      exact ⟨⟨hq1, h1⟩, hq2, this⟩
    · rintro ⟨⟨_, h1⟩, _, h2⟩
      exact ⟨h1, by nlinarith [Real.sin_neg_of_neg_of_neg_pi_lt h2 hq2]⟩
  have hK : ∀ q ∈ Icc 0 R ×ˢ Icc (-Real.pi) 0, Gp c q.1 q.2 ∈ U := by
    intro q hq
    apply hsub
    refine ⟨by rw [norm_Gp_sub c q.1 q.2 hq.1.1]; exact hq.1.2, ?_⟩
    rw [hG1]
    nlinarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hq.2.2 hq.2.1, hq.1.1]
  have hae : (Ioo 0 R ×ˢ Ioo (-Real.pi) 0 : Set (ℝ × ℝ)) =ᵐ[volume]
      (Icc 0 R ×ˢ Icc (-Real.pi) 0 : Set (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  rw [setIntegral_congr_set hae, polar_box P Q c U hU hP hQ 0 R (-Real.pi) 0 hR.le
    (by linarith) hK]
  -- arc term
  have harc : ∫ θ in (-Real.pi)..0, (R • Frad P Q c R θ - (0 : ℝ) • Frad P Q c 0 θ) =
      ∫ φ in (-Real.pi)..0,
        (Real.cos φ • P (pt (R * Real.cos φ) (h + R * Real.sin φ)) +
          Real.sin φ • Q (pt (R * Real.cos φ) (h + R * Real.sin φ))) * R := by
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [zero_smul, sub_zero, Frad_eq]
    have : c + pt (R * Real.cos φ) (R * Real.sin φ) = pt (R * Real.cos φ) (h + R * Real.sin φ) := by
      ext i; fin_cases i <;> simp [c, pt]
    rw [this]
  -- line term
  have hl0 : ∀ ρ, Fang P Q c ρ 0 = Q (pt ρ h) := by
    intro ρ
    have : Gp c ρ 0 = pt ρ h := by ext i; fin_cases i <;> simp [Gp, eθ, c, pt]
    simp [Fang, this]
  have hlpi : ∀ ρ, Fang P Q c ρ (-Real.pi) = -Q (pt (-ρ) h) := by
    intro ρ
    have : Gp c ρ (-Real.pi) = pt (-ρ) h := by ext i; fin_cases i <;> simp [Gp, eθ, c, pt]
    simp [Fang, this]
  have hQc : ContinuousOn (fun t => Q (pt t h)) (Icc (-R) R) := by
    have hpt : Continuous (fun t : ℝ => pt t h) := by
      have : (fun t : ℝ => pt t h) = fun t => t • pt 1 0 + h • pt 0 1 := by
        funext t; exact pt_lin t h
      rw [this]; fun_prop
    refine hQ.continuousOn.comp hpt.continuousOn fun t ht => hsub ?_
    refine ⟨?_, by simp [pt]⟩
    have : pt t h - pt 0 h = t • pt 1 0 := by ext i; fin_cases i <;> simp [pt]
    rw [this, norm_smul]
    have h1 : ‖(pt 1 0 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt]
    rw [h1, mul_one, Real.norm_eq_abs, abs_le]; exact ⟨ht.1, ht.2⟩
  have hint1 : IntervalIntegrable (fun t => Q (pt t h)) volume (-R) R := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le (by linarith)]
  have hint2 : IntervalIntegrable (fun t => Q (pt t h)) volume 0 R :=
    hint1.mono_set (by rw [uIcc_of_le hR.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl)
  have hint3 : IntervalIntegrable (fun t => Q (pt t h)) volume (-R) 0 :=
    hint1.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hR.le)
  have hint4 : IntervalIntegrable (fun t => Q (pt (-t) h)) volume 0 R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR.le]
    have hm : MapsTo (fun t : ℝ => -t) (Icc 0 R) (Icc (-R) R) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact hQc.comp continuous_neg.continuousOn hm
  have hline : ∫ ρ in (0 : ℝ)..R, (Fang P Q c ρ 0 - Fang P Q c ρ (-Real.pi)) =
      ∫ t in (-R)..R, Q (pt t h) := by
    simp only [hl0, hlpi, sub_neg_eq_add]
    rw [intervalIntegral.integral_add hint2 hint4, ← intervalIntegral.integral_add_adjacent_intervals hint3 hint2]
    rw [intervalIntegral.integral_comp_neg (fun t => Q (pt t h)), neg_zero]
    ring
  rw [harc, hline]
  ring
