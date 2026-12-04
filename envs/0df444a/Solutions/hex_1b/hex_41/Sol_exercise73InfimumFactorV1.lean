-- Prove2me | solution 1 for exercise73InfimumFactorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:10:17.283436+00:00
-- url     : https://prove2.me/submissions/9fa61f3a-ca58-4ad7-aade-f2c8ef3ac411

import Theorems.hex_7f.hex_a0.Thm_Kyprianou_Ch07_allTimeInfimumLaplaceLimit
import Theorems.hex_5a.hex_50.Thm_Kyprianou_Ch07_clippedSecantInfimumFromExtendedDerivative
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Theorems.hex_e8.hex_b2.Thm_Kyprianou_Ch04_runningInfimumExpRewardProperties
import Theorems.hex_b3.hex_ee.Thm_Kyprianou_Ch04_lowerBoundIffPositiveInfimumReward
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.WithTop
import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06 AvramDividend.Classical
open scoped NNReal ENNReal Topology
open Classical
set_option autoImplicit false

private theorem snChapterSevenCompletedRepresentationV1
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (psi : ℝ → ℝ) (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hnegOpen : nu (Ioi (0 : ℝ)) = 0)
    (hLaplace : ∀ q : ℝ, 0 ≤ q →
      (∫ w, Real.exp (q * X 1 w) ∂P) = Real.exp (psi q)) :
    ∃ F : Filtration NNReal (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)),
    ∃ L : SpectrallyNegativeLevy P.completion F,
      (∀ᵐ w ∂P.completion, ∀ t, L.X t w = X t w) ∧
      (∀ q : ℝ, 0 ≤ q → L.ψ q = psi q) := by
  have hneg : nu (Ici (0 : ℝ)) = 0 := by
    rw [show Ici (0 : ℝ) = Ioi 0 ∪ {0} from by ext x; simp [le_iff_eq_or_lt,or_comm]]
    exact le_antisymm ((measure_union_le (Ioi 0) {0}).trans (by rw [hnegOpen,hTriplet.1,zero_add])) bot_le
  let Y : NNReal → NullMeasurableSpace Omega P → ℝ := fun t w => X t w
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hId : @Measurable (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) := fun _ hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) P.completion = P := by
    ext A hA
    rw [Measure.map_apply hId hA]
    rfl
  have hY : IsRealLevyProcess P.completion Y := by
    refine ⟨fun t _ hs => ((hX.1 t) hs).nullMeasurableSet, hX.2.1, ?_, hX.2.2.2.1, hX.2.2.2.2⟩
    intro s t
    have hm (f : Omega → ℝ) (hf : Measurable f) :
        P.completion.map (fun w : NullMeasurableSpace Omega P => f w) = P.map f := by
      ext A hA
      have hfc : Measurable (fun w : NullMeasurableSpace Omega P => f w) :=
        fun _ hs => (hf hs).nullMeasurableSet
      rw [Measure.map_apply hfc hA, Measure.map_apply hf hA]
      rfl
    change P.completion.map (fun w : NullMeasurableSpace Omega P => X (s+t) w - X s w) =
      P.completion.map (fun w : NullMeasurableSpace Omega P => X t w)
    exact (hm (fun w : Omega => X (s+t) w - X s w)
      ((hX.1 (s+t)).sub (hX.1 s))).trans
      ((hX.2.2.1 s t).trans (hm (X t) (hX.1 t)).symm)
  have hYC : IsLevyKhintchineTriplet P.completion Y b sigma2 nu := by
    refine ⟨hTriplet.1, hTriplet.2.1, hTriplet.2.2.1, ?_⟩
    intro t theta
    have ht := hX.1 t
    have hm : Measurable (fun w : Omega =>
        Complex.exp (Complex.I * (↑(theta * X t w) : ℂ))) := by
      fun_prop
    have hi := integral_map hId.aemeasurable
      (show AEStronglyMeasurable (fun w : Omega =>
        Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)))
        (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
          (fun w => w) P.completion) from
          hm.aestronglyMeasurable)
    rw [hmap] at hi
    change (∫ w : NullMeasurableSpace Omega P,
      Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P.completion) = _
    rw [← hi]
    exact hTriplet.2.2.2 t theta
  obtain ⟨F,L,hEq,hb,hSig,hNu⟩ :=
    Kyprianou.Ch06.Bridges.spectrallyNegativeSourceToAvram
      P.completion Y b sigma2 nu hY hYC hneg
  refine ⟨F,L,hEq,?_⟩
  intro q hq
  have hm : Measurable (fun w : Omega => Real.exp (q * X 1 w)) :=
    (measurable_const.mul (hX.1 1)).exp
  have hi := integral_map hId.aemeasurable
    (show AEStronglyMeasurable (fun w : Omega => Real.exp (q * X 1 w))
      (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
        (fun w => w) P.completion) from by rw [hmap]; exact hm.aestronglyMeasurable)
  rw [hmap] at hi
  have hc : (∫ w, Real.exp (q * L.X 1 w) ∂P.completion) =
      ∫ w : Omega, Real.exp (q * X 1 w) ∂P := by
    rw [hi]
    apply integral_congr_ae
    filter_upwards [hEq] with w hw
    rw [hw 1]
  apply Real.exp_injective
  calc
    Real.exp (L.ψ q) = (∫ w, Real.exp (q * L.X 1 w) ∂P.completion) := by
      simpa [SpectrallyNegativeLevy.ψ] using (L.laplace 1 q hq).2.symm
    _ = _ := hc.trans (hLaplace q hq)


private theorem allTimeInfimumRewardMeasurableV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : SpectrallyNegativeLevy P F) (beta : ℝ) (hb : 0 < beta) :
    Measurable (fun w => if BddBelow (range (fun t : NNReal => L.X t w))
      then Real.exp (beta * sInf (range (fun t : NNReal => L.X t w))) else 0) := by
  classical
  let _ : IsProbabilityMeasure P := L.isProbability
  let g : NNReal × Omega → ℝ := fun z =>
    Real.exp (beta * sInf ((fun t : NNReal => L.X t z.2) '' Iic z.1))
  obtain ⟨hg,hg0,hg1,hga⟩ := Kyprianou.Ch04.runningInfimumExpRewardProperties P F L beta hb
  let a : ℕ → Omega → ℝ := fun n w => g (n,w)
  have hm (n : ℕ) : Measurable (a n) := hg.comp (measurable_const.prodMk measurable_id)
  have ha (w : Omega) : Antitone (fun n => a n w) := fun n k hnk =>
    hga w (by exact_mod_cast hnk)
  have he (w : Omega) : (⨅ n : ℕ, a n w) =
      if BddBelow (range (fun t : NNReal => L.X t w))
      then Real.exp (beta * sInf (range (fun t : NNReal => L.X t w))) else 0 := by
    let x : NNReal → ℝ := fun t => L.X t w
    have hbd (t : NNReal) : BddBelow (x '' Iic t) := by
      convert levy_path_bddBelow_finite_horizon L t w using 1
      ext y
      constructor <;> rintro ⟨s,hs,he⟩ <;> exact ⟨s,hs,he.symm⟩
    have hgb : BddBelow (range (fun n => a n w)) :=
      ⟨0,by rintro v ⟨n,rfl⟩; exact hg0 _⟩
    change (⨅ n, a n w) = if BddBelow (range x) then Real.exp (beta*sInf (range x)) else 0
    by_cases hx : BddBelow (range x)
    · rw [if_pos hx]
      have hlow : Real.exp (beta*sInf (range x)) ≤ ⨅ n, a n w := by
        apply le_ciInf
        intro n
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hb.le
        apply le_csInf (show (x '' Iic (n:NNReal)).Nonempty from ⟨x 0,0,by simp,rfl⟩)
        rintro y ⟨t,ht,rfl⟩
        exact csInf_le hx ⟨t,rfl⟩
      apply le_antisymm _ hlow
      have hpos : 0 < ⨅ n, a n w := (Real.exp_pos _).trans_le hlow
      have hlog : Real.log (⨅ n, a n w) / beta ≤ sInf (range x) := by
        apply le_csInf (range_nonempty x)
        rintro y ⟨t,rfl⟩
        obtain ⟨n,hn⟩ := exists_nat_ge t
        have h1 := ciInf_le hgb n
        have h2 : a n w ≤ Real.exp (beta*x t) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (csInf_le (hbd _) ⟨t,hn,rfl⟩) hb.le
        have hh := Real.log_le_log hpos (h1.trans h2)
        rw [Real.log_exp] at hh
        exact (div_le_iff₀ hb).2 (by simpa [mul_comm] using hh)
      have hh := Real.exp_le_exp.mpr ((div_le_iff₀ hb).mp hlog)
      rw [Real.exp_log hpos] at hh
      simpa [mul_comm] using hh
    · rw [if_neg hx]
      have hneg : ¬ 0 < ⨅ n, a n w := by
        intro hp
        exact hx ((Kyprianou.Ch04.lowerBoundIffPositiveInfimumReward x beta hb hbd).2 hp)
      exact le_antisymm (le_of_not_gt hneg) (le_ciInf fun n => hg0 _)
  have h := Measurable.iInf hm
  rw [show (fun w => if BddBelow (range (fun t : NNReal => L.X t w))
    then Real.exp (beta * sInf (range (fun t : NNReal => L.X t w))) else 0) =
    (fun w => ⨅ n, a n w) from funext fun w => (he w).symm]
  exact h

theorem solution
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (psi : ℝ → ℝ) (drift : WithBot ℝ)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hSpectralNegative : Pi (Ioi 0) = 0)
    (hNotNegativeSubordinator : ¬ ∀ᵐ w ∂P, Monotone (fun t : NNReal => -X t w))
    (hLaplace : ∀ theta : ℝ, 0 ≤ theta →
      (∫ w, Real.exp (theta * X 1 w) ∂P) = Real.exp (psi theta))
    (hPsi0 : psi 0 = 0)
    (hDerivative : Tendsto
      (fun theta : ℝ => (((psi theta - psi 0) / theta : ℝ) : WithBot ℝ))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds drift)) :
    let infFinite : Omega → Prop := fun w => ∃ M : ℝ, ∀ t : NNReal, -M ≤ X t w
    let infimum : Omega → ℝ := fun w => sInf {x : ℝ | ∃ t : NNReal, x = X t w}
    ∀ beta : ℝ, 0 < beta →
     ((drift < 0 →
        (∫ w, if infFinite w then Real.exp (beta * infimum w) else 0 ∂P) = 0) ∧
      (∀ d : ℝ, drift = (d : WithBot ℝ) → 0 ≤ d →
        (∫ w, if infFinite w then Real.exp (beta * infimum w) else 0 ∂P) =
          d * beta / psi beta)) := by
  classical
  dsimp only
  intro beta hb
  obtain ⟨F,L,hpath,hexp⟩ := snChapterSevenCompletedRepresentationV1
    P X b sigma2 Pi psi hX hTriplet hSpectralNegative hLaplace
  have hNot : ¬ ∀ᵐ w ∂P.completion, Antitone (fun t : NNReal => L.X t w) := by
    intro h
    apply hNotNegativeSubordinator
    filter_upwards [h,hpath] with w hL hE
    intro s t hst
    exact neg_le_neg (show X t w ≤ X s w from calc
      X t w = L.X t w := (hE t).symm
      _ ≤ L.X s w := hL hst
      _ = X s w := hE s)
  let g : NullMeasurableSpace Omega P → ℝ := fun w =>
    if BddBelow (range (fun t : NNReal => L.X t w))
      then Real.exp (beta * sInf (range (fun t : NNReal => L.X t w))) else 0
  let f : Omega → ℝ := fun w =>
    if (∃ M : ℝ, ∀ t : NNReal, -M ≤ X t w)
      then Real.exp (beta * sInf {x : ℝ | ∃ t : NNReal, x = X t w}) else 0
  have hg : Measurable g := allTimeInfimumRewardMeasurableV1 P.completion F L beta hb
  have hEq : f =ᵐ[P] g := by
    filter_upwards [hpath] with w hw
    have hS : {x : ℝ | ∃ t : NNReal, x = X t w} =
        range (fun t : NNReal => L.X t w) := by
      ext x
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨t,hw t⟩
      · rintro ⟨t,rfl⟩
        exact ⟨t,hw t⟩
    have hB : (∃ M : ℝ, ∀ t : NNReal, -M ≤ X t w) ↔
        BddBelow (range (fun t : NNReal => L.X t w)) := by
      constructor
      · rintro ⟨M,hM⟩
        refine ⟨-M,?_⟩
        rintro _ ⟨t,rfl⟩
        exact (hM t).trans_eq (hw t).symm
      · rintro ⟨M,hM⟩
        refine ⟨-M,?_⟩
        intro t
        simpa only [neg_neg,hw t] using hM ⟨t,rfl⟩
    simp only [f,g,hB,hS]
  have hId : @Measurable (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) := fun _ hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) P.completion = P := by
    ext A hA
    rw [Measure.map_apply hId hA]
    rfl
  have hI : (∫ w, f w ∂P) = ∫ w, g w ∂P.completion := by
    have hm : AEMeasurable f P := (show NullMeasurable (fun w : Omega => g w) P from hg).aemeasurable.congr hEq.symm
    have hi := integral_map hId.aemeasurable
      (show AEStronglyMeasurable f
        (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
          (fun w => w) P.completion) from by rw [hmap]; exact hm.aestronglyMeasurable)
    rw [hmap] at hi
    exact hi.trans (integral_congr_ae hEq)
  have hSlope := Kyprianou.Ch07.allTimeInfimumLaplaceLimit P.completion F L hNot beta hb
  change (∫ w, g w ∂P.completion) = _ at hSlope
  have hp : EqOn L.ψ psi (Ici (0 : ℝ)) := hexp
  have hc : ConvexOn ℝ (Ici (0 : ℝ)) psi :=
    (levy_laplace_exponent_convexOn_nonnegative L).congr hp
  have hm : MonotoneOn (fun theta : ℝ => psi theta / theta) (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    simpa only [hPsi0,sub_zero] using hc.secant_mono (show (0:ℝ) ∈ Ici (0:ℝ) from show (0:ℝ) ≤ 0 from le_rfl)
      hx'.le hy'.le hx'.ne' hy'.ne' hxy
  have hd : Tendsto (fun theta : ℝ => ((psi theta / theta : ℝ) : WithBot ℝ))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds drift) := by
    simpa only [hPsi0,sub_zero] using hDerivative
  have hs := Kyprianou.Ch07.clippedSecantInfimumFromExtendedDerivative psi drift hPsi0 hc hm hd
  have hSet : ((fun theta : ℝ => L.ψ theta / theta) '' Ioi 0) =
      ((fun theta : ℝ => psi theta / theta) '' Ioi 0) := by
    apply Set.image_congr
    intro t ht
    rw [hexp t (show 0 < t from ht).le]
  rw [hSet,hexp beta hb.le] at hSlope
  change ((drift < 0 → (∫ w, f w ∂P) = 0) ∧
      (∀ d : ℝ, drift = (d : WithBot ℝ) → 0 ≤ d →
        (∫ w, f w ∂P) = d * beta / psi beta))
  rw [hI,hSlope]
  exact ⟨fun h => by rw [hs.1 h,zero_mul,zero_div], fun d e h => by rw [hs.2 d e h]⟩
