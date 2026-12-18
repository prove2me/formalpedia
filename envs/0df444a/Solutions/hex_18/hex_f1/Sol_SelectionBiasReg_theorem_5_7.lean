-- Prove2me | solution 1 for SelectionBiasReg.theorem_5_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:28:33.644346+00:00
-- url     : https://prove2.me/submissions/010667df-6125-450a-89b9-de99ea9c34a0

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_a8.hex_b3.Def_SelectionBiasReg_DNV

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg.DNVProof

variable {k : ℕ}

/-- Two functions continuous on `Xs = supp μ` that agree `μ`-a.e. agree on `Xs`. -/
theorem eqOn_of_ae {Xs : Set (DNVSpace k)} {μ : Measure (DNVSpace k)} (hsupp : μ.support = Xs)
    {F G : DNVSpace k → ℝ} (hF : ContinuousOn F Xs) (hG : ContinuousOn G Xs)
    (hae : F =ᵐ[μ] G) : ∀ x ∈ Xs, F x = G x := by
  intro x hx
  by_contra hne
  have hc : ContinuousWithinAt (fun y => F y - G y) Xs x := (hF x hx).sub (hG x hx)
  have hev : ∀ᶠ y in nhdsWithin x Xs, F y - G y ≠ 0 :=
    hc.eventually_ne (sub_ne_zero.mpr hne)
  rcases mem_nhdsWithin.mp hev with ⟨U, hUo, hxU, hUsub⟩
  have hpos : 0 < μ U := (Measure.mem_support_iff_forall x).mp (hsupp ▸ hx) U (hUo.mem_nhds hxU)
  have h1 : μ (U ∩ Xs) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hae)
    intro y hy h
    exact hUsub hy (sub_eq_zero.mpr h)
  have h2 : μ Xsᶜ = 0 := by rw [← hsupp]; exact Measure.measure_compl_support
  have : μ U ≤ μ (U ∩ Xs) + μ Xsᶜ := by
    calc μ U ≤ μ ((U ∩ Xs) ∪ Xsᶜ) := measure_mono (fun y hy => by
            by_cases h : y ∈ Xs
            · exact Or.inl ⟨hy, h⟩
            · exact Or.inr h)
      _ ≤ _ := measure_union_le _ _
  rw [h1, h2, add_zero] at this
  exact absurd hpos (not_lt.mpr this)

/-- The analytic core: if `φ(w, z) = ℓ(w)` equals `h(p(w, z))` on the interior of `Xs`, with
`∂p/∂z ≠ 0` there, then `φ` is constant on `Xs`; with `φ(x₀) = 0` it vanishes on `Xs`. -/
theorem phi_zero {Xs : Set (DNVSpace k)} {x₀ : DNVSpace k}
    (hconn : IsConnected (interior Xs)) (hcl : Xs = closure (interior Xs)) (hx₀ : x₀ ∈ Xs)
    {ℓ : Rd k → ℝ} (hℓ : ContDiff ℝ 1 ℓ) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {pt : DNVSpace k → ℝ} (hpt : ContDiffOn ℝ 1 pt Xs)
    (hrank : ∀ x ∈ Xs, fderivWithin ℝ pt Xs x ((0 : Rd k), (1 : ℝ)) ≠ 0)
    (heq : ∀ x ∈ interior Xs, ℓ x.1 = h (pt x)) (hnorm : ℓ x₀.1 = 0) :
    ∀ x ∈ Xs, ℓ x.1 = 0 := by
  set φ : DNVSpace k → ℝ := fun x => ℓ x.1 with hφ
  have hℓd : Differentiable ℝ ℓ := hℓ.differentiable (by norm_num)
  have hφd : Differentiable ℝ φ := hℓd.comp differentiable_fst
  have hhd : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hderiv : Set.EqOn (fderiv ℝ φ) 0 (interior Xs) := by
    intro x hx
    have hXs : Xs ∈ nhds x := mem_interior_iff_mem_nhds.mp hx
    have hptd : DifferentiableAt ℝ pt x :=
      ((hpt.differentiableOn (by norm_num)) x (interior_subset hx)).differentiableAt hXs
    have hloc : φ =ᶠ[nhds x] fun y => h (pt y) := by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy using heq y hy
    have hcomp : fderiv ℝ φ x = (fderiv ℝ h (pt x)).comp (fderiv ℝ pt x) := by
      rw [hloc.fderiv_eq]
      exact fderiv_comp x (hhd (pt x)) hptd
    -- derivative of φ along e = (0,1) vanishes
    have hφe : fderiv ℝ φ x ((0 : Rd k), (1 : ℝ)) = 0 := by
      have : fderiv ℝ φ x = (fderiv ℝ ℓ x.1).comp (ContinuousLinearMap.fst ℝ (Rd k) ℝ) := by
        have := fderiv_comp x (hℓd x.1) (differentiableAt_fst (p := x))
        rw [fderiv_fst] at this
        exact this
      rw [this]; simp
    have hpe : fderiv ℝ pt x ((0 : Rd k), (1 : ℝ)) ≠ 0 := by
      have := hrank x (interior_subset hx)
      rwa [fderivWithin_of_mem_nhds hXs] at this
    have hh0 : fderiv ℝ h (pt x) = 0 := by
      rw [hcomp] at hφe
      simp only [ContinuousLinearMap.comp_apply] at hφe
      have h1 : fderiv ℝ h (pt x) 1 = 0 := by
        have hlin : fderiv ℝ h (pt x) (fderiv ℝ pt x ((0 : Rd k), (1 : ℝ))) =
            fderiv ℝ pt x ((0 : Rd k), (1 : ℝ)) * fderiv ℝ h (pt x) 1 := by
          rw [← smul_eq_mul, ← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
        rw [hlin] at hφe
        exact (mul_eq_zero.mp hφe).resolve_left hpe
      ext
      simpa using h1
    rw [hcomp, hh0]
    simp
  obtain ⟨c, hc⟩ := isOpen_interior.exists_is_const_of_fderiv_eq_zero hconn.isPreconnected
    hφd.differentiableOn hderiv
  have hclosed : IsClosed {x : DNVSpace k | φ x = c} :=
    isClosed_eq hφd.continuous continuous_const
  have hsub : Xs ⊆ {x | φ x = c} := by
    rw [hcl]; exact closure_minimal (fun x hx => hc x hx) hclosed
  have hc0 : c = 0 := by
    have := hsub hx₀
    simp only [Set.mem_ofPred_eq, hφ] at this
    rw [← this, hnorm]
  intro x hx
  have := hsub hx
  simp only [Set.mem_ofPred_eq, hφ] at this
  rw [this, hc0]

end SelectionBiasReg.DNVProof

open SelectionBiasReg SelectionBiasReg.DNVProof

theorem solution {k : ℕ} (Xs : Set (DNVSpace k)) (x₀ : DNVSpace k) :
    Condition1 (thetaDNV Xs x₀) := by
  intro θ hθ θ' hθ' hD hpos hker
  obtain ⟨_, _, C⟩ := hθ
  obtain ⟨_, _, C'⟩ := hθ'
  rw [← hD] at C'
  -- sections of the kernels agree a.e.
  have hsec : ∀ᵐ x ∂θ.D, ∀ᵐ y ∂(volume : Measure ℝ),
      obsKernel θ.f θ.s θ.q x y = obsKernel θ'.f θ'.s θ'.q x y :=
    Measure.ae_ae_of_ae_prod hker
  have hprop : propensity θ =ᵐ[θ.D] propensity θ' := by
    filter_upwards [hsec] with x hx
    exact integral_congr_ae hx
  have hmean : selectedMean θ =ᵐ[θ.D] selectedMean θ' := by
    filter_upwards [hsec] with x hx
    unfold selectedMean propensity
    rw [integral_congr_ae hx, integral_congr_ae (hx.mono fun y hy => by rw [hy])]
  obtain ⟨g, hg, hfg⟩ := C.outcome
  obtain ⟨g', hg', hfg'⟩ := C'.outcome
  obtain ⟨pt, lam, hpt, hlam, hp, hm, hrank, -⟩ := C.index_rank_positivity
  obtain ⟨pt', lam', hpt', hlam', hp', hm', -, -⟩ := C'.index_rank_positivity
  have hsupp := C.support_eq
  -- the continuous propensity versions coincide on Xs
  have hptae : pt =ᵐ[θ.D] pt' := (hp.symm.trans hprop).trans hp'
  have hpteq : ∀ x ∈ Xs, pt x = pt' x :=
    eqOn_of_ae hsupp hpt.continuousOn hpt'.continuousOn hptae
  -- f - f' = (λ' - λ) ∘ p a.e., hence on Xs
  have hfcont : Continuous θ.f := by
    have : θ.f = fun x => g x.1 := funext hfg
    rw [this]; exact (hg.continuous).comp continuous_fst
  have hfcont' : Continuous θ'.f := by
    have : θ'.f = fun x => g' x.1 := funext hfg'
    rw [this]; exact (hg'.continuous).comp continuous_fst
  have hlamc : Continuous lam := hlam.continuous
  have hlamc' : Continuous lam' := hlam'.continuous
  have hae2 : (fun x => θ.f x - θ'.f x) =ᵐ[θ.D] fun x => lam' (pt' x) - lam (pt x) := by
    filter_upwards [hm, hm', hmean] with x h1 h2 h3
    rw [h1, h2] at h3
    linarith
  have hon : ∀ x ∈ Xs, θ.f x - θ'.f x = lam' (pt' x) - lam (pt x) :=
    eqOn_of_ae hsupp (hfcont.sub hfcont').continuousOn
      ((hlamc'.comp_continuousOn hpt'.continuousOn).sub (hlamc.comp_continuousOn hpt.continuousOn))
      hae2
  have hzero := phi_zero (ℓ := fun w => g w - g' w) (h := fun t => lam' t - lam t) (pt := pt)
    C.interior_connected C.eq_closure_interior C.x₀_mem (hg.sub hg') (hlam'.sub hlam) hpt hrank
    (fun x hx => by
      have hxX := interior_subset hx
      have := hon x hxX
      rw [hfg, hfg', ← hpteq x hxX] at this
      simpa using this)
    (by
      have h1 := C.normalization
      have h2 := C'.normalization
      rw [hfg] at h1; rw [hfg'] at h2
      simp [h1, h2])
  -- f = f' on Xs, so {f ≠ f'} ⊆ Xsᶜ is null
  have hnull : θ.D {x | θ.f x ≠ θ'.f x} = 0 := by
    apply measure_mono_null _ (show θ.D Xsᶜ = 0 by rw [← hsupp]; exact Measure.measure_compl_support)
    intro x hx hxX
    apply hx
    have : g x.1 - g' x.1 = 0 := hzero x hxX
    rw [hfg, hfg']
    linarith
  exact absurd hpos (by rw [hnull]; exact lt_irrefl 0)
