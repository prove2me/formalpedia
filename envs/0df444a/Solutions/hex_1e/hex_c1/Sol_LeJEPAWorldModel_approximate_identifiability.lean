-- Prove2me | solution 1 for LeJEPAWorldModel.approximate_identifiability
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:48:23.410758+00:00
-- url     : https://prove2.me/submissions/fa43fdff-6a41-455c-9cd6-683e6bbbafa2

import Mathlib
import Definitions.hex_4d.hex_3c.Def_LeJEPAWorldModel_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LeJEPAWorldModel

theorem _root_.solution (N : ℕ) (ρ δ ε : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (h : (Fin N → ℝ) → Fin N → ℝ) (hmeas : Measurable h)
    (hL2 : ∀ i, MemLp (fun z => h z i) 2 (stdGaussian N))
    (hmean : ∀ i, ∫ z, h z i ∂stdGaussian N = 0)
    (halign : alignLoss N ρ h ≤ 2 * (1 - ρ) * (covMat N h).trace + δ)
    (hwhite : frobNorm (covMat N h - 1) ≤ ε) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin N) ℝ,
      ∫ z, sqNorm (h z - Q.mulVec z) ∂stdGaussian N ≤
        δ / (2 * ρ * (1 - ρ)) + (ε + δ / (2 * ρ * (1 - ρ))) ^ 2 := by
  have nonlinear_energy_le (N : ℕ) (ρ δ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (h : (Fin N → ℝ) → Fin N → ℝ) (hmeas : Measurable h)
    (hL2 : ∀ i, MemLp (fun z => h z i) 2 (stdGaussian N))
    (hmean : ∀ i, ∫ z, h z i ∂stdGaussian N = 0)
    (halign : alignLoss N ρ h ≤ 2 * (1 - ρ) * (covMat N h).trace + δ) :
    nonlinearEnergy N h ≤ δ / (2 * ρ * (1 - ρ)) := by
    let μ := gaussianReal 0 1
    let γ := stdGaussian N
    let s := Real.sqrt (1 - ρ^2)
    let T (p : (Fin N → ℝ) × (Fin N → ℝ)) := (p.1, ρ • p.1 + s • p.2)
    have mT : Measurable T := by dsimp [T]; fun_prop
    have hT : MeasurePreserving T (γ.prod γ) (ouPairLaw N ρ) := ⟨mT, rfl⟩
    letI : IsProbabilityMeasure γ := by dsimp [γ, stdGaussian]; infer_instance
    letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
    have fstLaw : MeasurePreserving Prod.fst (ouPairLaw N ρ) γ := by
      refine ⟨measurable_fst, ?_⟩
      rw [← hT.map_eq, Measure.map_map measurable_fst mT]
      change (γ.prod γ).map Prod.fst = γ
      simp
    let g (p : ℝ × ℝ) := ρ*p.1+s*p.2
    have scalarLaw : (μ.prod μ).map g = μ := by
      have ind := indepFun_prod (μ := μ) (ν := μ)
        (X := fun x : ℝ => ρ*x) (Y := fun y : ℝ => s*y) (by fun_prop) (by fun_prop)
      have cL (c : ℝ) : (μ.prod μ).map (fun p => c*p.1) =
          gaussianReal 0 (NNReal.mk (c^2) (sq_nonneg c)) := by
        rw [← Function.comp_def, ← Measure.map_map (by fun_prop) measurable_fst]
        simp [μ, gaussianReal_map_const_mul]
      have cR (c : ℝ) : (μ.prod μ).map (fun p => c*p.2) =
          gaussianReal 0 (NNReal.mk (c^2) (sq_nonneg c)) := by
        rw [← Function.comp_def, ← Measure.map_map (by fun_prop) measurable_snd]
        simp [μ, gaussianReal_map_const_mul]
      have eq := gaussianReal_add_gaussianReal_of_indepFun ind (cL ρ) (cR s)
      have vs : NNReal.mk (ρ^2) (sq_nonneg ρ) + NNReal.mk (s^2) (sq_nonneg s) = 1 := by
        ext
        change ρ^2+s^2=1
        rw [show s^2 = 1-ρ^2 by exact Real.sq_sqrt (by nlinarith [mul_pos hρ0 (sub_pos.mpr hρ1)])]
        ring
      simpa only [μ, g, Pi.add_def, vs, zero_add] using eq
    have sndLaw : MeasurePreserving Prod.snd (ouPairLaw N ρ) γ := by
      refine ⟨measurable_snd, ?_⟩
      rw [← hT.map_eq, Measure.map_map measurable_snd mT]
      have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => μ) (fun _ => μ)
      change (Measure.map (Prod.snd ∘ T) ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => μ)))) = γ
      rw [← mp.map_eq, Measure.map_map (measurable_snd.comp mT) mp.measurable]
      change (Measure.pi (fun _ : Fin N => μ.prod μ)).map (fun x i => g (x i)) = γ
      rw [Measure.pi_map_pi (f := fun _ => g) (by intro i; dsimp [g]; fun_prop)]
      simp only [scalarLaw]
      rfl
    have projExp (L : StrongDual ℝ (Fin N → ℝ)) (t : ℝ) :
        Integrable (fun z => Real.exp (t * L z)) γ := by
      let b := Pi.basisFun ℝ (Fin N)
      have decomp (z : Fin N → ℝ) : t * L z = ∑ i, (t * L (b i)) * z i := by
        have eq := congrArg L (b.sum_repr z)
        simp only [map_sum, map_smul, smul_eq_mul, b, Pi.basisFun_repr] at eq
        rw [← eq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [b]
        ring
      have h := Integrable.fintype_prod (μ := fun _ : Fin N => μ)
        (fun i => integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * L (b i)))
      apply h.congr
      filter_upwards with z
      rw [decomp z, Real.exp_sum]
    have tiltExp (g : (Fin N → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
        (hg2 : MemLp g 2 γ) (L : StrongDual ℝ (Fin N → ℝ)) :
        integrableExpSet L (γ.withDensity (fun x => ENNReal.ofReal (g x))) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      change Integrable (fun x => Real.exp (t * L x)) _
      rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_ofReal (hg0 _)]
      refine hg2.integrable_mul (show MemLp (fun x => Real.exp (t * L x)) 2 γ from ?_)
      apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      convert projExp L (2*t) using 1
      congr 1
      funext x
      rw [pow_two, ← Real.exp_add]
      congr 1 <;> ring
    have momentDetermines (ν κ : Measure (Fin N → ℝ)) [IsFiniteMeasure ν] [IsFiniteMeasure κ]
        (hn : ν = 0 ↔ κ = 0)
        (hν : ∀ L : StrongDual ℝ (Fin N → ℝ), integrableExpSet L ν = Set.univ)
        (hκ : ∀ L : StrongDual ℝ (Fin N → ℝ), integrableExpSet L κ = Set.univ)
        (hm : ∀ (L : StrongDual ℝ (Fin N → ℝ)) (n : ℕ),
          ∫ x, (L x)^n ∂ν = ∫ x, (L x)^n ∂κ) : ν = κ := by
      apply Measure.ext_of_charFunDual
      funext L
      have h1 (t : ℝ) : t ∈ interior (integrableExpSet L ν) := by simp [hν]
      have h2 (t : ℝ) : t ∈ interior (integrableExpSet L κ) := by simp [hκ]
      have a := (hasFPowerSeriesAt_mgf (h1 0)).eventually_hasSum_sub
      have b := (hasFPowerSeriesAt_mgf (h2 0)).eventually_hasSum_sub
      simp only [zero_mul, Real.exp_zero, mul_one, hm] at a
      simp only [zero_mul, Real.exp_zero, mul_one] at b
      have near : mgf L ν =ᶠ[𝓝 0] mgf L κ := by
        filter_upwards [a,b] with t ht ht' using ht.unique ht'
      have same := AnalyticOnNhd.eq_of_eventuallyEq
        (𝕜 := ℝ) (fun t _ => analyticAt_mgf (h1 t))
        (fun t _ => analyticAt_mgf (h2 t)) near
      rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
        ← complexMGF_mul_I L.continuous.measurable.aemeasurable,
        ← complexMGF_mul_I L.continuous.measurable.aemeasurable]
      exact eqOn_complexMGF_of_mgf' same hn (h1 _)
    have projPower (L : StrongDual ℝ (Fin N → ℝ)) (n : ℕ) :
        MemLp (fun x => L x ^ n) 2 γ := by
      have ex : integrableExpSet L γ = Set.univ := Set.eq_univ_of_forall (projExp L)
      apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      simp_rw [← pow_mul]
      exact integrable_pow_of_mem_interior_integrableExpSet (by simp [ex]) _
    have annihilator (u : (Fin N → ℝ) → ℝ) (mu : Measurable u) (u2 : MemLp u 2 γ)
        (orth : ∀ (L : StrongDual ℝ (Fin N → ℝ)) (n : ℕ), ∫ z, u z * L z ^ n ∂γ = 0) :
        ∀ᵐ z ∂γ, u z = 0 := by
      let a := fun x => max (u x) 0
      let b := fun x => max (-u x) 0
      let ν := γ.withDensity (fun x => ENNReal.ofReal (a x))
      let κ := γ.withDensity (fun x => ENNReal.ofReal (b x))
      have a0 (x) : 0 ≤ a x := le_max_right _ _
      have b0 (x) : 0 ≤ b x := le_max_right _ _
      have ma : Measurable a := mu.max measurable_const
      have mb : Measurable b := mu.neg.max measurable_const
      letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal
        (u2.pos_part.integrable (by norm_num)).2
      letI : IsFiniteMeasure κ := isFiniteMeasure_withDensity_ofReal
        (u2.neg_part.integrable (by norm_num)).2
      have hm (L : StrongDual ℝ (Fin N → ℝ)) (n : ℕ) :
          ∫ x, L x ^ n ∂ν = ∫ x, L x ^ n ∂κ := by
        have power := projPower L n
        have split (x) : u x * L x ^ n = a x * L x ^ n - b x * L x ^ n := by
          dsimp [a,b]
          rcases le_total 0 (u x) with h|h <;> simp [max_eq_left, max_eq_right, h, neg_nonpos, neg_nonneg] <;> ring
        have e := orth L n
        simp_rw [split] at e
        rw [integral_sub (f := fun x => a x * L x ^ n) (g := fun x => b x * L x ^ n) (u2.pos_part.integrable_mul power) (u2.neg_part.integrable_mul power)] at e
        dsimp only [ν,κ]
        rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
          integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        simpa only [smul_eq_mul, ENNReal.toReal_ofReal (a0 _), ENNReal.toReal_ofReal (b0 _)] using sub_eq_zero.mp e
      have mass := hm 0 0
      simp only [pow_zero, integral_const, smul_eq_mul, mul_one] at mass
      have nz : ν = 0 ↔ κ = 0 := by
        rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero]
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp mass ▸ Iff.rfl
      have eq := momentDetermines ν κ nz (tiltExp a ma a0 u2.pos_part)
        (tiltExp b mb b0 u2.neg_part) hm
      have ae := (withDensity_eq_iff_of_sigmaFinite (μ := γ)
        (ma.ennreal_ofReal.aemeasurable) (mb.ennreal_ofReal.aemeasurable)).mp eq
      filter_upwards [ae] with x hx
      have h := congrArg ENNReal.toReal hx
      simp only [ENNReal.toReal_ofReal (a0 _), ENNReal.toReal_ofReal (b0 _)] at h
      change max (u x) 0 = max (-u x) 0 at h
      grind
    let P (i : StrongDual ℝ (Fin N → ℝ) × ℕ) : Lp ℝ 2 γ :=
      (projPower i.1 i.2).toLp _
    have denseP : (Submodule.span ℝ (Set.range P)).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro u hu
      refine Lp.ext (Filter.EventuallyEq.trans (g := (0 : (Fin N → ℝ) → ℝ))
        (annihilator u (Lp.stronglyMeasurable u).measurable (Lp.memLp u) ?_) (Lp.coeFn_zero ℝ 2 γ).symm)
      intro L n
      have e := (Submodule.mem_orthogonal' _ _).mp hu (P (L,n))
        (Submodule.subset_span (Set.mem_range_self _))
      rw [MeasureTheory.L2.inner_def] at e
      refine Eq.trans (integral_congr_ae ?_) e
      filter_upwards [(projPower L n).coeFn_toLp] with x hx
      change u x * L x ^ n = inner ℝ (u x) (((projPower L n).toLp _) x)
      rw [hx, Real.inner_apply, mul_comm]
    classical
    have powerExpansion (n : ℕ) : ∃ (s : Finset ℕ) (c : ℕ → ℝ),
        ∀ x : ℝ, x^n = ∑ k ∈ s, c k * hermiteNormalized k x := by
      let seq : Polynomial.Sequence ℤ := ⟨Polynomial.hermite, Polynomial.degree_hermite⟩
      have units (i : ℕ) : IsUnit (seq i).leadingCoeff := by
        change IsUnit (Polynomial.hermite i).leadingCoeff
        rw [(Polynomial.hermite_monic i).leadingCoeff]
        exact isUnit_one
      let B := seq.basis units
      let d := B.repr (Polynomial.X ^ n)
      refine ⟨d.support, fun k => (d k : ℝ) * Real.sqrt (k.factorial : ℝ), fun x => ?_⟩
      have e := B.linearCombination_repr (Polynomial.X ^ n)
      change ∑ k ∈ d.support, d k • B k = Polynomial.X ^ n at e
      have val := congrArg (Polynomial.aeval x : Polynomial ℤ → ℝ) e
      simp only [map_sum, map_zsmul, map_pow, Polynomial.aeval_X, zsmul_eq_mul] at val
      rw [← val]
      apply Finset.sum_congr rfl
      intro k _
      simp only [map_mul, map_intCast]
      change (d k : ℝ) * Polynomial.aeval x (seq.basis units k) = _
      rw [Polynomial.Sequence.basis_eq_self]
      change (d k : ℝ) * hermiteHe k x = _
      unfold hermiteNormalized
      have hk : 0 < Real.sqrt (k.factorial : ℝ) := by positivity
      field_simp
    let S := Submodule.span ℝ (Set.range (multiHermite (N := N)))
    have monomialSpan (k : Fin N → ℕ) :
        (fun z : Fin N → ℝ => ∏ i, z i ^ k i) ∈ S := by
      choose s c hc using powerExpansion
      have expand : (fun z : Fin N → ℝ => ∏ i, z i ^ k i) =
          ∑ α ∈ Fintype.piFinset (fun i => s (k i)),
            (∏ i, c (k i) (α i)) • multiHermite α := by
        funext z
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, multiHermite,
          ← Finset.prod_mul_distrib]
        rw [← Finset.prod_univ_sum (fun i => s (k i)) (fun i j => c (k i) j * hermiteNormalized j (z i))]
        simp_rw [← hc]
      rw [expand]
      exact S.sum_mem fun α _ => S.smul_mem _ (Submodule.subset_span ⟨α,rfl⟩)
    have projectionSpan (L : StrongDual ℝ (Fin N → ℝ)) (n : ℕ) :
        (fun z => L z ^ n) ∈ S := by
      let b := Pi.basisFun ℝ (Fin N)
      let c := fun i => L (b i)
      have coord (z : Fin N → ℝ) : L z = ∑ i, c i * z i := by
        have e := congrArg L (b.sum_repr z)
        simpa only [map_sum, map_smul, Pi.basisFun_repr, b, c, smul_eq_mul, mul_comm] using e.symm
      let t := Finset.piAntidiag (Finset.univ : Finset (Fin N)) n
      have expand : (fun z => L z ^ n) =
          ∑ k ∈ t, ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, c i ^ k i) •
            (fun z : Fin N → ℝ => ∏ i, z i ^ k i) := by
        funext z
        rw [coord, Finset.sum_pow_eq_sum_piAntidiag]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
          mul_assoc, t]
      rw [expand]
      exact S.sum_mem fun k _ => S.smul_mem _ (monomialSpan k)
    have pairHerm (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (α β : Fin N → ℕ) :
        ∫ p, multiHermite α p.2 * multiHermite β p.1 ∂ouPairLaw N ρ =
          if α = β then ρ ^ (∑ j, α j) else 0 := by
      classical
      have factors :
          (∏ j, if α j = β j then ρ ^ α j else (0:ℝ)) =
          (if α = β then ρ ^ (∑ j, α j) else 0) := by
        split_ifs with he
        · subst β
          simp [Finset.prod_pow_eq_pow_sum]
        · obtain ⟨j, hj⟩ := Function.ne_iff.mp he
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      let μ := gaussianReal 0 1
      let s := Real.sqrt (1-ρ^2)
      let F (a b : ℕ) (p : ℝ × ℝ) :=
        hermiteNormalized a (ρ*p.1+s*p.2) * hermiteNormalized b p.1
      suffices scalar : ∀ a b, ∫ p, F a b p ∂μ.prod μ = if a=b then ρ^a else 0 by
        have cont (n : ℕ) : Continuous (hermiteNormalized n) := by
          unfold hermiteNormalized hermiteHe
          fun_prop
        have c (α : Fin N → ℕ) : Continuous (multiHermite α) := by
          unfold multiHermite
          fun_prop
        unfold ouPairLaw
        rw [integral_map (by fun_prop) (by exact ((c α).comp continuous_snd |>.mul
          ((c β).comp continuous_fst)).aestronglyMeasurable)]
        have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => μ) (fun _ => μ)
        unfold stdGaussian
        dsimp only [μ] at mp
        rw [← mp.integral_comp']
        change (∫ p, (∏ j, hermiteNormalized (α j) (ρ * (p j).1 + s * (p j).2)) *
          ∏ j, hermiteNormalized (β j) (p j).1 ∂Measure.pi (fun _ => μ.prod μ)) = _
        simp_rw [← Finset.prod_mul_distrib]
        change (∫ p, ∏ j, F (α j) (β j) (p j) ∂Measure.pi (fun _ => μ.prod μ)) = _
        rw [integral_fintype_prod_eq_prod]
        simp_rw [scalar]
        exact factors
      have polyInt (P : Polynomial ℝ) : Integrable (fun x => P.eval x) μ := by
        induction P using Polynomial.induction_on' with
        | add P Q hP hQ => simpa only [Polynomial.eval_add, Pi.add_def] using hP.add hQ
        | monomial n a =>
          have hp := integrable_pow_of_mem_interior_integrableExpSet
            (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) n
          simpa [Polynomial.eval_monomial] using hp.const_mul a
      have weighted (f : ℝ → ℝ) (hf : Integrable f μ) :
          Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
        rw [show μ = volume.withDensity (gaussianPDF 0 1) from
          gaussianReal_of_var_ne_zero _ one_ne_zero] at hf
        simpa [Pi.smul_apply, smul_eq_mul] using
          (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
            (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hf
      have pdfD (x : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
        have dq : HasDerivAt (fun t : ℝ => -t^2/2) (-x) x := by
          exact (((hasDerivAt_id x).pow 2).neg.div_const 2).congr_deriv (by simp [id]; ring)
        have de := dq.exp.const_mul (Real.sqrt (2*Real.pi))⁻¹
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        exact de.congr_deriv (by ring)
      have stein (f f' : ℝ → ℝ) (d : ∀ x, HasDerivAt f (f' x) x)
          (hf : Integrable f μ) (hf' : Integrable f' μ)
          (hxf : Integrable (fun x => x * f x) μ) :
          ∫ x, x * f x ∂μ = ∫ x, f' x ∂μ := by
        have w := (weighted _ hxf).neg
        have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
          (u := gaussianPDFReal 0 1) (v := f) (u' := fun x => -x * gaussianPDFReal 0 1 x)
          (v' := f') (fun x _ => pdfD x) (fun x _ => d x)
          (weighted _ hf') (by convert w using 1; ext x; simp; ring) (weighted _ hf)
        dsimp only [μ]
        rw [integral_gaussianReal_eq_integral_smul (f := fun x => x * f x) one_ne_zero,
          integral_gaussianReal_eq_integral_smul (f := f') one_ne_zero]
        simp only [smul_eq_mul]
        rw [ibp]
        simp only [neg_mul, ← integral_neg, neg_neg]
        apply integral_congr_ae
        filter_upwards with x
        ring
      have hd (n : ℕ) : (Polynomial.hermite (n+1)).derivative =
          Polynomial.C (n+1 : ℤ) * Polynomial.hermite n := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Polynomial.hermite_succ (n+1), Polynomial.derivative_sub,
            Polynomial.derivative_mul, Polynomial.derivative_X, ih,
            Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.hermite_succ n]
          push_cast
          simp only [map_add, map_one]
          ring
      have contract (k : ℕ) (z : ℝ) : (∫ x, hermiteHe k (ρ*z+s*x) ∂μ) = ρ^k * hermiteHe k z := by
        let y := fun x : ℝ => ρ * z + s*x
        have hs : s^2 = 1-ρ^2 := Real.sq_sqrt (by nlinarith [mul_nonneg hρ0.le (sub_nonneg.mpr hρ1)])
        have hInt (n : ℕ) : Integrable (fun x => hermiteHe n (y x)) μ := by
          convert polyInt (((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp
              (Polynomial.C (ρ*z) + Polynomial.C s * Polynomial.X)) using 1
          congr 1
          funext x
          rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_map_algebraMap]
          rfl
        have hxInt (n : ℕ) : Integrable (fun x => x * hermiteHe n (y x)) μ := by
          convert polyInt (Polynomial.X * (((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp
              (Polynomial.C (ρ*z) + Polynomial.C s * Polynomial.X))) using 1
          congr 1
          funext x
          rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_map_algebraMap]
          rfl
        have recH (n : ℕ) (x : ℝ) : hermiteHe (n+2) x =
            x * hermiteHe (n+1) x - (n+1 : ℝ) * hermiteHe n x := by
          unfold hermiteHe
          rw [Polynomial.hermite_succ (n+1), hd]
          simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_add, map_natCast, map_one]
        change (∫ x, hermiteHe k (y x) ∂μ) = _
        induction k using Nat.twoStepInduction with
        | zero => simp [μ, hermiteHe]
        | one =>
          have hi : Integrable (fun x : ℝ => x) μ :=
            (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
          simp only [hermiteHe, Polynomial.hermite_one, Polynomial.aeval_X, pow_one, y]
          rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
          simp [μ]
          rw [integral_const_mul s (fun a : ℝ => a), integral_id_gaussianReal, mul_zero]
        | more n ih0 ih1 =>
          have d (x : ℝ) : HasDerivAt (fun t => hermiteHe (n+1) (y t))
              ((s*(n+1)) * hermiteHe n (y x)) x := by
            have dy : HasDerivAt y s x := by
              simpa [y] using ((hasDerivAt_id x).const_mul s).const_add (ρ*z)
            convert ((Polynomial.hermite (n+1)).hasDerivAt_aeval (y x)).comp x dy using 1
            all_goals try rfl
            all_goals simp only [hd, hermiteHe, map_mul, Polynomial.aeval_C, map_add, map_natCast, map_one] <;> ring
          have st := stein _ _ d (hInt _) ((hInt n).const_mul _) (hxInt _)
          rw [integral_const_mul] at st
          have eqn (x : ℝ) : hermiteHe (n+2) (y x) =
              (ρ*z)*hermiteHe (n+1) (y x) + s*(x*hermiteHe (n+1) (y x)) -
              (n+1 : ℝ)*hermiteHe n (y x) := by rw [recH]; dsimp [y]; ring
          simp_rw [eqn]
          rw [integral_sub (f := fun x => (ρ*z)*hermiteHe (n+1) (y x) + s*(x*hermiteHe (n+1) (y x)))
            (g := fun x => (n+1 : ℝ)*hermiteHe n (y x)) (by exact ((hInt (n+1)).const_mul (ρ*z)).add ((hxInt (n+1)).const_mul s))
            ((hInt n).const_mul _), integral_add ((hInt (n+1)).const_mul (ρ*z)) ((hxInt (n+1)).const_mul s)]
          simp only [integral_const_mul, st, ih0, ih1, recH n z, pow_succ]
          linear_combination (ρ^n * (n+1) * hermiteHe n z) * hs
      let H := hermiteHe
      have ip (P : Polynomial ℤ) : Integrable (fun x : ℝ => Polynomial.aeval x P) μ := by
        simpa only [Polynomial.eval_map_algebraMap] using polyInt (P.map (algebraMap ℤ ℝ))
      have adj (n : ℕ) (P : Polynomial ℤ) :
          ∫ x, H (n+1) x * Polynomial.aeval x P ∂μ =
          ∫ x, H n x * Polynomial.aeval x P.derivative ∂μ := by
        let A := Polynomial.hermite n
        let U := fun x : ℝ => Polynomial.aeval x A * Polynomial.aeval x P
        let V := fun x : ℝ => Polynomial.aeval x A.derivative * Polynomial.aeval x P
        let W := fun x : ℝ => Polynomial.aeval x A * Polynomial.aeval x P.derivative
        have iU : Integrable U μ := by simpa only [U, map_mul] using ip (A*P)
        have iV : Integrable V μ := by simpa only [V, map_mul] using ip (A.derivative*P)
        have iW : Integrable W μ := by simpa only [W, map_mul] using ip (A*P.derivative)
        have ixU : Integrable (fun x => x*U x) μ := by
          convert ip (Polynomial.X*(A*P)) using 1
          funext x
          rw [map_mul, map_mul, Polynomial.aeval_X]
        have st := stein U (fun x => V x + W x)
          (fun x => (A.hasDerivAt_aeval x).mul (P.hasDerivAt_aeval x)) iU (iV.add iW) ixU
        have he (x : ℝ) : H (n+1) x * Polynomial.aeval x P = x * U x - V x := by
          simp only [H, hermiteHe, Polynomial.hermite_succ n, map_mul, map_sub, Polynomial.aeval_X, U, V, A]
          ring
        simp_rw [he]
        rw [integral_sub ixU iV, st, integral_add iV iW, add_sub_cancel_left]
        rfl
      have zeroH (n : ℕ) : ∫ x, H (n+1) x ∂μ = 0 := by
        simpa [H, hermiteHe] using adj n 1
      have orth (a b : ℕ) : ∫ x, H a x * H b x ∂μ = if a=b then (a.factorial : ℝ) else 0 := by
        induction a generalizing b with
        | zero =>
          cases b with
          | zero => simp [H, hermiteHe, μ]
          | succ b => simpa only [H, hermiteHe, Polynomial.hermite_zero, map_one, one_mul,
              Nat.zero_ne_add_one, if_false] using zeroH b
        | succ a ih =>
          cases b with
          | zero => simpa [H, hermiteHe] using zeroH a
          | succ b =>
            have eq := adj a (Polynomial.hermite (b+1))
            rw [hd] at eq
            change (∫ x, H (a+1) x * H (b+1) x ∂μ) = _ at eq
            rw [eq]
            have fac (x : ℝ) : H a x * Polynomial.aeval x (Polynomial.C (b+1 : ℤ)*Polynomial.hermite b) =
                (b+1 : ℝ)*(H a x * H b x) := by
              simp only [H, hermiteHe, map_mul, Polynomial.aeval_C, map_add, map_natCast, map_one]
              ring
            simp_rw [fac]
            rw [integral_const_mul, ih]
            by_cases hab : a=b
            · subst b; simp [Nat.factorial_succ]
            · simp [hab]
      intro a b
      let Y (p : ℝ × ℝ) := ρ*p.1+s*p.2
      have mom (n : ℕ) : MemLp Y n (μ.prod μ) := by
        have h := memLp_id_gaussianReal' (μ := 0) (v := 1) (n : ℝ≥0∞) (by simp)
        exact ((h.comp_fst μ).const_mul ρ).add ((h.comp_snd μ).const_mul s)
      have polyL2 (P : Polynomial ℤ) : MemLp (fun p => Polynomial.aeval (Y p) P) 2 (μ.prod μ) := by
        induction P using Polynomial.induction_on' with
        | add P Q hP hQ => simpa only [map_add, Pi.add_def] using hP.add hQ
        | monomial n c =>
          have hn : MemLp (fun p => Y p ^ n) 2 (μ.prod μ) := by
            apply (memLp_two_iff_integrable_sq (by dsimp [Y]; fun_prop)).mpr
            simpa only [← pow_mul, Real.norm_eq_abs, ← abs_pow, Nat.mul_two,
              pow_add, abs_mul_abs_self] using (mom (n*2)).integrable_norm_pow'
          simpa only [Polynomial.aeval_monomial] using hn.const_mul ((algebraMap ℤ ℝ) c)
      have hB : MemLp (fun x : ℝ => H b x) 2 μ := by
        apply (memLp_two_iff_integrable_sq ((Polynomial.hermite b).continuous_aeval.aestronglyMeasurable)).mpr
        convert ip ((Polynomial.hermite b)^2) using 1
        funext x
        rw [map_pow]
      let G (p : ℝ × ℝ) := H a (Y p) * H b p.1
      have iG : Integrable G (μ.prod μ) :=
        ((hB.comp_fst μ).mul' (polyL2 (Polynomial.hermite a)) : MemLp G 1 _).integrable le_rfl
      have raw : ∫ p, G p ∂μ.prod μ = ρ^a*(if a=b then (a.factorial : ℝ) else 0) := by
        rw [integral_prod G iG]
        change (∫ x, ∫ t, H a (ρ*x+s*t) * H b x ∂μ ∂μ) = _
        simp_rw [integral_mul_const, show ∀ x, (∫ t, H a (ρ*x+s*t) ∂μ) = ρ^a*H a x from contract a]
        simp_rw [mul_assoc, integral_const_mul, orth]
      have ef (p : ℝ × ℝ) : F a b p = G p * ((Real.sqrt a.factorial * Real.sqrt b.factorial)⁻¹) := by
        dsimp [F, G, H, hermiteNormalized, Y]
        ring_nf
      simp_rw [ef]
      rw [integral_mul_const, raw]
      split_ifs with eq
      · subst b
        rw [← sq, Real.sq_sqrt (by positivity)]
        have ha : (a.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      · ring
    have hmCont (α : Fin N → ℕ) : Continuous (multiHermite α) := by
      unfold multiHermite hermiteNormalized hermiteHe
      fun_prop
    have stdOrth (α β : Fin N → ℕ) :
        ∫ z, multiHermite α z * multiHermite β z ∂γ = if α = β then 1 else 0 := by
      have e := pairHerm 1 (by norm_num) (by norm_num) α β
      unfold ouPairLaw at e
      rw [integral_map (by fun_prop) (by exact ((hmCont α).comp continuous_snd |>.mul
        ((hmCont β).comp continuous_fst)).aestronglyMeasurable)] at e
      simp only [one_pow, sub_self, Real.sqrt_zero, one_smul, zero_smul, add_zero] at e
      have me : AEStronglyMeasurable (fun z => multiHermite α z * multiHermite β z) γ :=
        ((hmCont α).mul (hmCont β)).aestronglyMeasurable
      have mp : MeasurePreserving Prod.fst (γ.prod γ) γ := ⟨measurable_fst, by simp⟩
      have pull : ∫ p : (Fin N → ℝ) × (Fin N → ℝ), multiHermite α p.1 * multiHermite β p.1 ∂γ.prod γ =
          ∫ z, multiHermite α z * multiHermite β z ∂γ := by
        rw [← integral_map measurable_fst.aemeasurable (f := fun z => multiHermite α z * multiHermite β z)
          ((hmCont α).mul (hmCont β)).aestronglyMeasurable, mp.map_eq]
      exact pull.symm.trans e
    have hMem (α : Fin N → ℕ) : MemLp (multiHermite α) 2 γ := by
      apply (memLp_two_iff_integrable_sq (hmCont α).aestronglyMeasurable).mpr
      have e := stdOrth α α
      simp only [if_pos rfl, ← sq] at e
      by_contra h
      rw [integral_undef h] at e
      norm_num at e
    let V (α : Fin N → ℕ) := (hMem α).toLp _
    have hOrth : Orthonormal ℝ V := by
      rw [orthonormal_iff_ite]
      intro α β
      rw [MeasureTheory.L2.inner_def]
      refine Eq.trans (integral_congr_ae ?_) (stdOrth α β)
      filter_upwards [(hMem α).coeFn_toLp, (hMem β).coeFn_toLp] with z h1 h2
      change inner ℝ (((hMem α).toLp _) z) (((hMem β).toLp _) z) = _
      rw [h1,h2,Real.inner_apply,mul_comm]
    let K := Submodule.span ℝ (Set.range V)
    have liftSpan (g) (hg : g ∈ S) : ∃ h : MemLp g 2 γ, h.toLp g ∈ K := by
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨α,rfl⟩ := hx
        exact ⟨hMem α, Submodule.subset_span ⟨α,rfl⟩⟩
      | zero => exact ⟨MemLp.zero, K.zero_mem⟩
      | add x y hx hy ih jh =>
        obtain ⟨a,ha⟩ := ih
        obtain ⟨b,hb⟩ := jh
        exact ⟨a.add b, K.add_mem ha hb⟩
      | smul c x hx ih =>
        obtain ⟨a,ha⟩ := ih
        exact ⟨a.const_smul c, K.smul_mem c ha⟩
    have full : ⊤ ≤ K.topologicalClosure := by
      rw [← denseP]
      apply Submodule.topologicalClosure_mono
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨L,n⟩,rfl⟩
      exact (liftSpan _ (projectionSpan L n)).choose_spec
    let B := HilbertBasis.mk hOrth full
    let A := (Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) Prod.fst fstLaw).toContinuousLinearMap
    let D := (Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) Prod.snd sndLaw).toContinuousLinearMap
    let d (α : Fin N → ℕ) := ∑ i, α i
    have Bcoe (α) : ⇑(B α) =ᵐ[γ] multiHermite α := by
      simpa only [B, HilbertBasis.coe_mk, V] using (hMem α).coeFn_toLp
    have cross (α β : Fin N → ℕ) :
        inner ℝ (A (B α)) (D (B β)) = if β = α then ρ ^ d β else 0 := by
      rw [MeasureTheory.L2.inner_def]
      refine Eq.trans (integral_congr_ae ?_) (pairHerm ρ hρ0 hρ1.le β α)
      filter_upwards [Lp.coeFn_compMeasurePreserving (B α) fstLaw,
        Lp.coeFn_compMeasurePreserving (B β) sndLaw,
        fstLaw.quasiMeasurePreserving.ae_eq_comp (Bcoe α),
        sndLaw.quasiMeasurePreserving.ae_eq_comp (Bcoe β)] with p h1 h2 h3 h4
      change inner ℝ ((Lp.compMeasurePreserving _ fstLaw (B α)) p)
        ((Lp.compMeasurePreserving _ sndLaw (B β)) p) = _
      rw [Real.inner_apply,h1,h2,h3,h4]
      exact mul_comm _ _
    let unit (i : Fin N) : Fin N → ℕ := Pi.single i 1
    have degreeOne (α) (h : d α = 1) : ∃ i, α = unit i := by
      let k : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm α
      have e : k.sum (fun _ n => n) = 1 := by simpa [Finsupp.sum_fintype, k, d] using h
      obtain ⟨i,hi⟩ := (Finsupp.sum_eq_one_iff k).mp e
      exact ⟨i, by simpa [k, unit, Finsupp.single_eq_pi_single] using congrArg DFunLike.coe hi⟩
    have inj : Function.Injective unit := by
      intro i j h
      by_contra ne
      have e := congrFun h i
      simp [unit, Pi.single_apply, ne, Ne.symm ne] at e
    have hu (i : Fin N) (z : Fin N → ℝ) : multiHermite (unit i) z = z i := by
      unfold multiHermite
      rw [Finset.prod_eq_single i]
      · simp [unit,hermiteNormalized,hermiteHe]
      · intro j _ hj
        simp [unit, Pi.single_eq_of_ne hj, hermiteNormalized,hermiteHe]
      · simp
    let M := linearPart N h
    have coord (i : Fin N) : MemLp (fun z : Fin N → ℝ => z i) 2 γ :=
      (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i)
    have gram (i j : Fin N) : ∫ z, z i * z j ∂γ = if i=j then 1 else 0 := by
      by_cases eq : i=j
      · subst j
        have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral measurable_id'.aemeasurable] at hv
        simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
        simpa only [γ, stdGaussian, if_true, pow_two] using
          (integral_comp_eval (i := i) (μ := fun _ : Fin N => gaussianReal 0 1)
            (f := fun x : ℝ => x^2) (by fun_prop)).trans hv
      · have ind : iIndepFun (fun (k : Fin N) (z : Fin N → ℝ) => z k) γ :=
          iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
        rw [(ind.indepFun eq).integral_fun_mul_eq_mul_integral
          (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable]
        simp [eq, γ, stdGaussian, integral_eval]
    have mixed (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
        ∫ z, A.mulVec z i * z j ∂γ = A i j := by
      simp_rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum]
      · simp only [integral_const_mul, gram, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      · intro k _
        exact ((coord k).integrable_mul (coord j)).const_mul _ 
    have linL2 (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
        MemLp (fun z => A.mulVec z i) 2 γ := by
      simp_rw [Matrix.mulVec_apply_eq_sum]
      exact memLp_finsetSum Finset.univ (fun k _ => (coord k).const_mul (A i k))
    have orthRes (i j : Fin N) :
        ∫ z, (h z i - M.mulVec z i) * z j ∂γ = 0 := by
      simp_rw [sub_mul]
      rw [integral_sub (μ := γ) (f := fun z => h z i * z j) (g := fun z => M.mulVec z i * z j) ((hL2 i).integrable_mul (coord j))
        ((linL2 M i).integrable_mul (coord j)), mixed]
      exact sub_self _
    let r (z : Fin N → ℝ) := h z - M.mulVec z
    have rL2 (i : Fin N) : MemLp (fun z => r z i) 2 γ := (hL2 i).sub (linL2 M i)
    have residualCross (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
        ∫ z, r z i * A.mulVec z i ∂γ = 0 := by
      simp_rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
      have term (z : Fin N → ℝ) (j : Fin N) :
          r z i * (A i j * z j) = A i j * (r z i * z j) := by ring
      simp_rw [term]
      rw [integral_finsetSum]
      · simp only [integral_const_mul, show ∀ j, ∫ z, r z i * z j ∂γ = 0 from orthRes i,
          mul_zero, Finset.sum_const_zero]
      · intro j _
        exact ((rL2 i).integrable_mul (coord j)).const_mul _
    let R : Matrix (Fin N) (Fin N) ℝ := fun i j => ∫ z, r z i * r z j ∂γ
    have diag (i : Fin N) : 0 ≤ R i i := integral_nonneg (fun z => mul_self_nonneg _)
    have traceR : R.trace = nonlinearEnergy N h := by
      change (∑ i, ∫ z, r z i * r z i ∂γ) = ∫ z, ∑ i, (r z i)^2 ∂γ
      rw [integral_finsetSum _ fun i _ => (rL2 i).integrable_sq]
      simp [pow_two]
    have covariance (i j : Fin N) : covMat N h i j = (M * M.transpose) i j + R i j := by
      simp only [covMat, hmean, sub_zero]
      have decomp (z : Fin N → ℝ) : h z i * h z j =
          (r z i * r z j + r z i * M.mulVec z j) +
          (r z j * M.mulVec z i + M.mulVec z i * M.mulVec z j) := by
        dsimp [r]
        ring
      have mixedRow (u v : Fin N) : ∫ z, r z u * M.mulVec z v ∂γ = 0 := by
        let B : Matrix (Fin N) (Fin N) ℝ := fun _ k => M v k
        exact residualCross B u
      have lin (u v : Fin N) : ∫ z, M.mulVec z u * M.mulVec z v ∂γ = (M*M.transpose) u v := by
        have expand (z : Fin N → ℝ) : M.mulVec z u * M.mulVec z v =
            ∑ k, M v k * (M.mulVec z u * z k) := by
          conv_lhs => rhs; rw [Matrix.mulVec_apply_eq_sum]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        simp_rw [expand]
        rw [integral_finsetSum]
        · simp only [integral_const_mul, mixed, Matrix.mul_apply, Matrix.transpose_apply]
          apply Finset.sum_congr rfl
          intro k _
          ring
        · intro k _
          exact ((linL2 M u).integrable_mul (coord k)).const_mul _
      simp_rw [decomp]
      have intRR : Integrable (fun z => r z i * r z j) γ := (rL2 i).integrable_mul (rL2 j)
      have intRL (u v : Fin N) : Integrable (fun z => r z u * M.mulVec z v) γ :=
        (rL2 u).integrable_mul (linL2 M v)
      have intLL : Integrable (fun z => M.mulVec z i * M.mulVec z j) γ :=
        (linL2 M i).integrable_mul (linL2 M j)
      rw [integral_add (f := fun z => r z i * r z j + r z i * M.mulVec z j)
        (g := fun z => r z j * M.mulVec z i + M.mulVec z i * M.mulVec z j)
        (intRR.add (intRL i j)) ((intRL j i).add intLL),
        integral_add intRR (intRL i j), integral_add (intRL j i) intLL, mixedRow, mixedRow, lin]
      dsimp [R, γ]
      ring
  
    have row (i : Fin N) :
        let var := ∫ z, h z i ^ 2 ∂γ
        let corr := ∫ p, h p.2 i * h p.1 i ∂ouPairLaw N ρ
        corr ≤ ρ^2 * var + (ρ-ρ^2) * (M*M.transpose) i i := by
      dsimp only
      let f := fun z => h z i
      have hf2 : MemLp f 2 γ := hL2 i
      let X := hf2.toLp f
      let c (α : Fin N → ℕ) := B.repr X α
      have evalD (α) : inner ℝ (A (B α)) (D X) = c α * ρ ^ d α := by
        have h := (B.hasSum_repr X).mapL ((innerSL ℝ (A (B α))).comp D)
        have term (β) : ((innerSL ℝ (A (B α))).comp D) (B.repr X β • B β) =
            if β = α then c α * ρ ^ d α else 0 := by
          simp only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
            inner_smul_right, cross]
          split_ifs with hβ
          · subst β; rfl
          · ring
        simp_rw [term] at h
        exact h.unique (hasSum_ite_eq α _)
      have variance : inner ℝ X X = ∫ z, f z ^ 2 ∂γ := by
        rw [MeasureTheory.L2.inner_def]
        refine Eq.trans (integral_congr_ae ?_) rfl
        filter_upwards [hf2.coeFn_toLp] with z hz
        change inner ℝ ((hf2.toLp f) z) ((hf2.toLp f) z) = _
        rw [Real.inner_apply,hz,sq]
      have energy : HasSum (fun α => c α ^ 2) (∫ z, f z ^ 2 ∂γ) := by
        rw [← variance]
        convert! B.hasSum_inner_mul_inner X X using 1
        funext α
        change (B.repr X α)^2 = _
        rw [B.repr_apply_apply, sq, real_inner_comm X (B α)]
      have corr : HasSum (fun α => c α^2 * ρ ^ d α)
          (inner ℝ (D X) (A X)) := by
        have h := (B.hasSum_repr X).mapL ((innerSL ℝ (D X)).comp A)
        convert! h using 1
        funext α
        simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_smul,
          innerSL_apply_apply, inner_smul_right]
        rw [real_inner_comm (A (B α)) (D X), evalD]
        change c α ^ 2 * ρ ^ d α = c α * (c α * ρ ^ d α)
        ring
      have pairVal : inner ℝ (D X) (A X) = ∫ p, f p.2 * f p.1 ∂ouPairLaw N ρ := by
        rw [MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_compMeasurePreserving X fstLaw, Lp.coeFn_compMeasurePreserving X sndLaw,
          fstLaw.quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp,
          sndLaw.quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp] with p h1 h2 h3 h4
        change inner ℝ ((Lp.compMeasurePreserving _ sndLaw X) p)
          ((Lp.compMeasurePreserving _ fstLaw X) p) = _
        rw [Real.inner_apply,h1,h2,h3,h4]
        rfl
      have c0 : c 0 = 0 := by
        change B.repr X 0 = 0
        rw [B.repr_apply_apply, MeasureTheory.L2.inner_def]
        refine Eq.trans (integral_congr_ae ?_) (hmean i)
        filter_upwards [Bcoe 0,hf2.coeFn_toLp] with z hz hfz
        change inner ℝ ((B 0) z) ((hf2.toLp f) z) = _
        simp [f,Real.inner_apply,hz,hfz,multiHermite,hermiteNormalized,hermiteHe]
  
      have coeff (j) : c (unit j) = M i j := by
        change B.repr X (unit j) = _
        rw [B.repr_apply_apply, MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [Bcoe (unit j),hf2.coeFn_toLp] with z hz hfz
        change inner ℝ ((B (unit j)) z) ((hf2.toLp f) z) = _
        rw [Real.inner_apply,hz,hfz,hu]
        exact mul_comm _ _
      let U := Finset.univ.image unit
      have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional (Fin N → ℕ))
        (s := U) (f := fun α => if α ∈ U then (ρ-ρ^2)*c α^2 else 0)
        (fun α ha => by simp [ha])
      have hv : (∑ α ∈ U, if α ∈ U then (ρ-ρ^2)*c α^2 else 0) =
          (ρ-ρ^2)*(M*M.transpose) i i := by
        rw [Finset.sum_congr rfl (fun a ha => if_pos ha)]
        dsimp only [U]
        rw [Finset.sum_image (fun a _ b _ hab => inj hab), Matrix.mul_apply, Finset.mul_sum]
        simp [coeff, Matrix.transpose_apply, sq]
      rw [hv] at hs
      rw [pairVal] at corr
      apply hasSum_le _ corr ((energy.mul_left (ρ^2)).add hs)
      intro α
      change c α^2 * ρ ^ d α ≤ ρ^2 * c α^2 + (if α ∈ U then _ else _)
      split_ifs with ha
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
        simp [d, unit, Pi.single_apply, Finset.sum_ite_eq', Finset.sum_ite_eq]
        <;> ring_nf <;> exact le_rfl
      · by_cases hd : d α = 0
        · have az : α = 0 := by
            funext j
            exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hd.le)
          subst α
          simp [c0]
        · have hn : d α ≠ 1 := by
            intro he
            obtain ⟨j,rfl⟩ := degreeOne α he
            exact ha (Finset.mem_image_of_mem unit (Finset.mem_univ j))
          have hp := pow_le_pow_of_le_one hρ0.le hρ1.le (show 2 ≤ d α by omega)
          nlinarith [mul_nonneg (sq_nonneg (c α)) (sub_nonneg.mpr hp)]
    have lossRow (i : Fin N) :
        2*(1-ρ)*covMat N h i i + (2*ρ*(1-ρ))*R i i ≤
          ∫ p, (h p.2 i - h p.1 i)^2 ∂ouPairLaw N ρ := by
      let f := fun z => h z i
      have a := (hL2 i).comp_measurePreserving fstLaw
      have b := (hL2 i).comp_measurePreserving sndLaw
      have pull (P : ((Fin N → ℝ) × (Fin N → ℝ)) → Fin N → ℝ)
          (hp : MeasurePreserving P (ouPairLaw N ρ) γ) :
          ∫ p, f (P p)^2 ∂ouPairLaw N ρ = ∫ z, f z^2 ∂γ := by
        rw [← hp.map_eq, integral_map hp.measurable.aemeasurable]
        rw [hp.map_eq]
        exact ((hL2 i).integrable_sq).aestronglyMeasurable
      have eq (p : (Fin N → ℝ) × (Fin N → ℝ)) : (h p.2 i - h p.1 i)^2 =
          (f p.2^2 + f p.1^2) - 2*(f p.2*f p.1) := by dsimp [f]; ring
      simp_rw [eq]
      rw [integral_sub (μ := ouPairLaw N ρ) (f := fun p => f p.2^2 + f p.1^2) (g := fun p => 2*(f p.2*f p.1)) (b.integrable_sq.add a.integrable_sq) ((b.integrable_mul a).const_mul 2),
        integral_add (μ := ouPairLaw N ρ) (f := fun p => f p.2^2) (g := fun p => f p.1^2) b.integrable_sq a.integrable_sq, integral_const_mul, pull _ sndLaw, pull _ fstLaw]
      have v : covMat N h i i = ∫ z, f z^2 ∂γ := by simp [covMat,hmean,f,γ,sq]
      have t := row i
      change (∫ p, f p.2 * f p.1 ∂ouPairLaw N ρ) ≤ ρ^2 * (∫ z, f z^2 ∂γ) + _ at t
      rw [← v] at t ⊢
      rw [covariance] at t ⊢
      linarith only [t]
    have hgap : 0 < 2*ρ*(1-ρ) := by positivity
    apply (le_div_iff₀ hgap).mpr
    have low := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lossRow i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at low
    have al : alignLoss N ρ h = ∑ i, ∫ p, (h p.2 i - h p.1 i)^2 ∂ouPairLaw N ρ := by
      apply integral_finsetSum
      intro i _
      exact (((hL2 i).comp_measurePreserving sndLaw).sub ((hL2 i).comp_measurePreserving fstLaw)).integrable_sq
    change 2*(1-ρ)*(covMat N h).trace + (2*ρ*(1-ρ))*R.trace ≤ _ at low
    rw [traceR, ← al] at low
    linarith
  have linear_part_near_orthogonal (N : ℕ) (ε : ℝ)
    (h : (Fin N → ℝ) → Fin N → ℝ) (hmeas : Measurable h)
    (hL2 : ∀ i, MemLp (fun z => h z i) 2 (stdGaussian N))
    (hmean : ∀ i, ∫ z, h z i ∂stdGaussian N = 0)
    (hwhite : frobNorm (covMat N h - 1) ≤ ε) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin N) ℝ,
      frobNorm (linearPart N h - Q) ≤ ε + nonlinearEnergy N h := by
    classical
    have scalarBound (σ : ℝ) (hs : 0 ≤ σ) : (σ-1)^2 ≤ (σ^2-1)^2 := by
      nlinarith [mul_nonneg (sq_nonneg (σ-1)) (show 0 ≤ σ*(σ+2) by positivity)]
    have frobTrace (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) :
        Real.sqrt (∑ i, (v i)^2) ≤ ∑ i, v i := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨Finset.sum_nonneg (fun i _ => hv i), ?_⟩
      rw [pow_two, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)) (hv i)
    let μ := stdGaussian N
    let M := linearPart N h
    have coord (i : Fin N) : MemLp (fun z : Fin N → ℝ => z i) 2 μ :=
      (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i)
    have gram (i j : Fin N) : ∫ z, z i * z j ∂μ = if i=j then 1 else 0 := by
      by_cases eq : i=j
      · subst j
        have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral measurable_id'.aemeasurable] at hv
        simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
        simpa only [μ, stdGaussian, if_true, pow_two] using
          (integral_comp_eval (i := i) (μ := fun _ : Fin N => gaussianReal 0 1)
            (f := fun x : ℝ => x^2) (by fun_prop)).trans hv
      · have ind : iIndepFun (fun (k : Fin N) (z : Fin N → ℝ) => z k) μ :=
          iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
        rw [(ind.indepFun eq).integral_fun_mul_eq_mul_integral
          (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable]
        simp [eq, μ, stdGaussian, integral_eval]
    have mixed (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
        ∫ z, A.mulVec z i * z j ∂μ = A i j := by
      simp_rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum]
      · simp only [integral_const_mul, gram, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      · intro k _
        exact ((coord k).integrable_mul (coord j)).const_mul _ 
    have linL2 (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
        MemLp (fun z => A.mulVec z i) 2 μ := by
      simp_rw [Matrix.mulVec_apply_eq_sum]
      exact memLp_finsetSum Finset.univ (fun k _ => (coord k).const_mul (A i k))
    have orthRes (i j : Fin N) :
        ∫ z, (h z i - M.mulVec z i) * z j ∂μ = 0 := by
      simp_rw [sub_mul]
      rw [integral_sub (μ := μ) (f := fun z => h z i * z j) (g := fun z => M.mulVec z i * z j) ((hL2 i).integrable_mul (coord j))
        ((linL2 M i).integrable_mul (coord j)), mixed]
      exact sub_self _
    let r (z : Fin N → ℝ) := h z - M.mulVec z
    have rL2 (i : Fin N) : MemLp (fun z => r z i) 2 μ := (hL2 i).sub (linL2 M i)
    have cross (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
        ∫ z, r z i * A.mulVec z i ∂μ = 0 := by
      simp_rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
      have term (z : Fin N → ℝ) (j : Fin N) :
          r z i * (A i j * z j) = A i j * (r z i * z j) := by ring
      simp_rw [term]
      rw [integral_finsetSum]
      · simp only [integral_const_mul, show ∀ j, ∫ z, r z i * z j ∂μ = 0 from orthRes i,
          mul_zero, Finset.sum_const_zero]
      · intro j _
        exact ((rL2 i).integrable_mul (coord j)).const_mul _
    let R : Matrix (Fin N) (Fin N) ℝ := fun i j => ∫ z, r z i * r z j ∂μ
    have diag (i : Fin N) : 0 ≤ R i i := integral_nonneg (fun z => mul_self_nonneg _)
    have traceR : R.trace = nonlinearEnergy N h := by
      change (∑ i, ∫ z, r z i * r z i ∂μ) = ∫ z, ∑ i, (r z i)^2 ∂μ
      rw [integral_finsetSum _ fun i _ => (rL2 i).integrable_sq]
      simp [pow_two]
    have covariance (i j : Fin N) : covMat N h i j = (M * M.transpose) i j + R i j := by
      simp only [covMat, hmean, sub_zero]
      have decomp (z : Fin N → ℝ) : h z i * h z j =
          (r z i * r z j + r z i * M.mulVec z j) +
          (r z j * M.mulVec z i + M.mulVec z i * M.mulVec z j) := by
        dsimp [r]
        ring
      have mixedRow (u v : Fin N) : ∫ z, r z u * M.mulVec z v ∂μ = 0 := by
        let B : Matrix (Fin N) (Fin N) ℝ := fun _ k => M v k
        exact cross B u
      have lin (u v : Fin N) : ∫ z, M.mulVec z u * M.mulVec z v ∂μ = (M*M.transpose) u v := by
        have expand (z : Fin N → ℝ) : M.mulVec z u * M.mulVec z v =
            ∑ k, M v k * (M.mulVec z u * z k) := by
          conv_lhs => rhs; rw [Matrix.mulVec_apply_eq_sum]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        simp_rw [expand]
        rw [integral_finsetSum]
        · simp only [integral_const_mul, mixed, Matrix.mul_apply, Matrix.transpose_apply]
          apply Finset.sum_congr rfl
          intro k _
          ring
        · intro k _
          exact ((linL2 M u).integrable_mul (coord k)).const_mul _
      simp_rw [decomp]
      have intRR : Integrable (fun z => r z i * r z j) μ := (rL2 i).integrable_mul (rL2 j)
      have intRL (u v : Fin N) : Integrable (fun z => r z u * M.mulVec z v) μ :=
        (rL2 u).integrable_mul (linL2 M v)
      have intLL : Integrable (fun z => M.mulVec z i * M.mulVec z j) μ :=
        (linL2 M i).integrable_mul (linL2 M j)
      rw [integral_add (f := fun z => r z i * r z j + r z i * M.mulVec z j)
        (g := fun z => r z j * M.mulVec z i + M.mulVec z i * M.mulVec z j)
        (intRR.add (intRL i j)) ((intRL j i).add intLL),
        integral_add intRR (intRL i j), integral_add (intRL j i) intLL, mixedRow, mixedRow, lin]
      dsimp [R, μ]
      ring
    let v (i : Fin N) := (rL2 i).toLp (fun z => r z i)
    have innerR (i j : Fin N) : inner ℝ (v i) (v j) = R i j := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(rL2 i).coeFn_toLp, (rL2 j).coeFn_toLp] with z hi hj
      change inner ℝ ((v i) z) ((v j) z) = r z i * r z j
      dsimp only [v]
      rw [hi, hj, Real.inner_apply]
    have cauchy (i j : Fin N) : R i j ^ 2 ≤ R i i * R j j := by
      have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (v i) (v j)) 2
      simpa only [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, innerR] using cs
    have boundR : frobNorm R ≤ nonlinearEnergy N h := by
      rw [← traceR]
      apply Real.sqrt_le_iff.mpr
      refine ⟨Finset.sum_nonneg fun i _ => diag i, ?_⟩
      change (∑ i, ∑ j, R i j^2) ≤ (∑ i, R i i)^2
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => cauchy i j
    letI := Matrix.frobeniusSeminormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℝ)
    have frob (A : Matrix (Fin N) (Fin N) ℝ) : frobNorm A = ‖A‖ := by
      rw [Matrix.frobenius_norm_def, frobNorm, Real.sqrt_eq_rpow]
      simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    have defect : frobNorm (M*M.transpose-1) ≤ ε + nonlinearEnergy N h := by
      have eq : M*M.transpose-1 = (covMat N h-1)-R := by
        ext i j
        simp only [Matrix.sub_apply, covariance]
        ring
      rw [eq, frob]
      exact (norm_sub_le _ _).trans (add_le_add ((frob _).symm.le.trans hwhite)
        ((frob _).symm.le.trans boundR))
    suffices polar : ∃ Q ∈ Matrix.orthogonalGroup (Fin N) ℝ,
        frobNorm (M-Q) ≤ frobNorm (M*M.transpose-1) by
      obtain ⟨Q, hQ, hMQ⟩ := polar
      exact ⟨Q, hQ, hMQ.trans defect⟩
    have trF (A : Matrix (Fin N) (Fin N) ℝ) : frobNorm A = Real.sqrt (A * A.transpose).trace := by
      simp [frobNorm, Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]
    have leftF (A B : Matrix (Fin N) (Fin N) ℝ) (ha : A.transpose * A = 1) :
        frobNorm (A*B) = frobNorm B := by
      rw [trF, trF, Matrix.transpose_mul, ← Matrix.mul_assoc,
        Matrix.trace_mul_cycle, ← Matrix.mul_assoc A.transpose, ha, one_mul]
    have rightF (A B : Matrix (Fin N) (Fin N) ℝ) (hb : B * B.transpose = 1) :
        frobNorm (A*B) = frobNorm A := by
      rw [trF, trF, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hb, one_mul]
    have herm : (M*M.transpose).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
    let U : Matrix (Fin N) (Fin N) ℝ := herm.eigenvectorUnitary
    have hu : U ∈ Matrix.orthogonalGroup (Fin N) ℝ := herm.eigenvectorUnitary.property
    have u1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hu
    have u2 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hu
    let B : Matrix (Fin N) (Fin N) ℝ := U.transpose * M
    let d := herm.eigenvalues
    have BB : B * B.transpose = Matrix.diagonal d := by
      dsimp only [B]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
        Matrix.mul_assoc U.transpose M]
      have H := herm.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at H
      exact H
    let row (i : Fin N) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (B i)
    have prod (i j : Fin N) : inner ℝ (row i) (row j) = Matrix.diagonal d j i := by
      simpa [row, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply] using
        congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A j i) BB
    let s (i : Fin N) := ‖row i‖
    have sd (i : Fin N) : s i ^ 2 = d i := by
      simpa [s, real_inner_self_eq_norm_sq] using prod i i
    let good : Set (Fin N) := {i | s i ≠ 0}
    let w (i : Fin N) := (s i)⁻¹ • row i
    have onb : Orthonormal ℝ (good.domRestrict w) := by
      rw [orthonormal_iff_ite]
      intro i j
      change inner ℝ ((s i)⁻¹ • row i) ((s j)⁻¹ • row j) = _
      rw [real_inner_smul_left, real_inner_smul_right, prod]
      by_cases e : i = j
      · subst j
        simp only [Matrix.diagonal_apply_eq, ← sd, if_pos rfl]
        field_simp [show s i ≠ 0 from i.property] <;> simp
      · have ne : (j : Fin N) ≠ i := fun h => e (Subtype.ext h.symm)
        simp [Matrix.diagonal_apply, ne, e]
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = Fintype.card (Fin N)) onb
    have scale (i : Fin N) : s i • b i = row i := by
      by_cases hi : s i = 0
      · have hz : row i = 0 := norm_eq_zero.mp hi
        simp [hi, hz]
      · rw [hb i hi]
        simp [w, smul_smul, hi]
    let V : Matrix (Fin N) (Fin N) ℝ := fun i j => b i j
    have vv : V * V.transpose = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply]
      simpa [V, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, eq_comm] using b.inner_eq_ite j i
    have bv : B = Matrix.diagonal s * V := by
      ext i j
      rw [Matrix.diagonal_mul]
      simpa [V, row] using
        (congrArg (fun x : EuclideanSpace ℝ (Fin N) => x j) (scale i)).symm
    have fac : M = U * B := by rw [show U * B = U * (U.transpose * M) from rfl, ← Matrix.mul_assoc, u1, one_mul]
    refine ⟨U * V, (Matrix.mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, vv, one_mul, u1]
    have h1 : M - U*V = U * ((Matrix.diagonal s - 1)*V) := by
      rw [Matrix.sub_mul, one_mul, ← bv, Matrix.mul_sub, ← fac]
    have h2 : M*M.transpose-1 = U * (Matrix.diagonal d - 1) * U.transpose := by
      rw [← BB, Matrix.mul_sub, mul_one, Matrix.sub_mul, u1,
        ← Matrix.mul_assoc, ← fac, Matrix.mul_assoc M, ← Matrix.transpose_mul, ← fac]
    rw [h1, h2, leftF _ _ u2, rightF _ _ vv, rightF _ _ (by simpa using u2), leftF _ _ u2]
    have diagF (a : Fin N → ℝ) : frobNorm (Matrix.diagonal a - 1) =
        Real.sqrt (∑ i, (a i - 1)^2) := by
      rw [← Matrix.diagonal_one', Matrix.diagonal_sub]
      simp [frobNorm, Matrix.diagonal_apply, ite_pow]
    rw [diagF, diagF]
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum fun i _ => by simpa only [sd] using scalarBound (s i) (norm_nonneg _)
  have he : 0 ≤ ε := (Real.sqrt_nonneg _).trans hwhite
  have hw : 0 ≤ nonlinearEnergy N h := by
    apply integral_nonneg
    intro z
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  let D := δ / (2*ρ*(1-ρ))
  have combine (Q : Matrix (Fin N) (Fin N) ℝ)
      (p : ∫ z, sqNorm (h z - Q.mulVec z) ∂stdGaussian N =
        nonlinearEnergy N h + (frobNorm (linearPart N h - Q))^2)
      (a : nonlinearEnergy N h ≤ D)
      (b : frobNorm (linearPart N h - Q) ≤ ε + nonlinearEnergy N h) :
      ∫ z, sqNorm (h z - Q.mulVec z) ∂stdGaussian N ≤ D + (ε+D)^2 := by
    rw [p]
    apply add_le_add a
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (b.trans (add_le_add_right a ε)) 2
  let μ := stdGaussian N
  let M := linearPart N h
  have coord (i : Fin N) : MemLp (fun z : Fin N → ℝ => z i) 2 μ :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i)
  have gram (i j : Fin N) : ∫ z, z i * z j ∂μ = if i=j then 1 else 0 := by
    by_cases eq : i=j
    · subst j
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable] at hv
      simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
      simpa only [μ, stdGaussian, if_true, pow_two] using
        (integral_comp_eval (i := i) (μ := fun _ : Fin N => gaussianReal 0 1)
          (f := fun x : ℝ => x^2) (by fun_prop)).trans hv
    · have ind : iIndepFun (fun (k : Fin N) (z : Fin N → ℝ) => z k) μ :=
        iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
      rw [(ind.indepFun eq).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable]
      simp [eq, μ, stdGaussian, integral_eval]
  have mixed (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
      ∫ z, A.mulVec z i * z j ∂μ = A i j := by
    simp_rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul, gram, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    · intro k _
      exact ((coord k).integrable_mul (coord j)).const_mul _ 
  have linL2 (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
      MemLp (fun z => A.mulVec z i) 2 μ := by
    simp_rw [Matrix.mulVec_apply_eq_sum]
    exact memLp_finsetSum Finset.univ (fun k _ => (coord k).const_mul (A i k))
  have orthRes (i j : Fin N) :
      ∫ z, (h z i - M.mulVec z i) * z j ∂μ = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub (μ := μ) (f := fun z => h z i * z j) (g := fun z => M.mulVec z i * z j) ((hL2 i).integrable_mul (coord j))
      ((linL2 M i).integrable_mul (coord j)), mixed]
    exact sub_self _
  let r (z : Fin N → ℝ) := h z - M.mulVec z
  have rL2 (i : Fin N) : MemLp (fun z => r z i) 2 μ := (hL2 i).sub (linL2 M i)
  have cross (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
      ∫ z, r z i * A.mulVec z i ∂μ = 0 := by
    simp_rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    have term (z : Fin N → ℝ) (j : Fin N) :
        r z i * (A i j * z j) = A i j * (r z i * z j) := by ring
    simp_rw [term]
    rw [integral_finsetSum]
    · simp only [integral_const_mul, show ∀ j, ∫ z, r z i * z j ∂μ = 0 from orthRes i,
        mul_zero, Finset.sum_const_zero]
    · intro j _
      exact ((rL2 i).integrable_mul (coord j)).const_mul _
  have rowSq (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
      ∫ z, A.mulVec z i ^ 2 ∂μ = ∑ j, A i j ^ 2 := by
    have ex (z : Fin N → ℝ) : A.mulVec z i ^ 2 = ∑ j, A i j * (A.mulVec z i * z j) := by
      conv_lhs => rw [pow_two]; rhs; rw [Matrix.mulVec_apply_eq_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [ex]
    rw [integral_finsetSum]
    · simp only [integral_const_mul, mixed, pow_two]
    · intro j _
      exact ((linL2 A i).integrable_mul (coord j)).const_mul _
  have pyth (Q : Matrix (Fin N) (Fin N) ℝ) :
      ∫ z, sqNorm (h z - Q.mulVec z) ∂μ =
      nonlinearEnergy N h + frobNorm (M-Q)^2 := by
    let A := M-Q
    have split (z : Fin N → ℝ) (i : Fin N) :
        (h z i - Q.mulVec z i)^2 = (r z i)^2 + (A.mulVec z i)^2 + 2*(r z i * A.mulVec z i) := by
      simp only [A, r, Matrix.sub_mulVec, Pi.sub_apply]
      ring
    have row (i : Fin N) : ∫ z, (h z i - Q.mulVec z i)^2 ∂μ =
        (∫ z, (r z i)^2 ∂μ) + ∑ j, A i j ^ 2 := by
      simp_rw [split]
      rw [integral_add (f := fun z => r z i ^ 2 + A.mulVec z i ^ 2) (g := fun z => 2*(r z i * A.mulVec z i)) (by exact (rL2 i).integrable_sq.add (linL2 A i).integrable_sq)
        (((rL2 i).integrable_mul (linL2 A i)).const_mul 2),
        integral_add (rL2 i).integrable_sq (linL2 A i).integrable_sq,
        integral_const_mul, cross, rowSq, mul_zero, add_zero]
    change (∫ z, ∑ i, (h z i - Q.mulVec z i)^2 ∂μ) =
      (∫ z, ∑ i, (r z i)^2 ∂μ) + (Real.sqrt (∑ i, ∑ j, A i j^2))^2
    rw [Real.sq_sqrt (by positivity), integral_finsetSum (μ := μ) (f := fun i z => (h z i - Q.mulVec z i)^2) Finset.univ (fun i _ =>
      ((hL2 i).sub (linL2 Q i)).integrable_sq), integral_finsetSum _ (fun i _ => (rL2 i).integrable_sq)]
    simp_rw [row, Finset.sum_add_distrib]
  obtain ⟨Q, hQ, bound⟩ := linear_part_near_orthogonal N ε h hmeas hL2 hmean hwhite
  exact ⟨Q, hQ, combine Q (pyth Q) (nonlinear_energy_le N ρ δ hρ0 hρ1 h hmeas hL2 hmean halign) bound⟩

end LeJEPAWorldModel
