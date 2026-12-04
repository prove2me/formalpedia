-- Prove2me | solution 1 for exercise73StrictAllTimePassageV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:17:07.504589+00:00
-- url     : https://prove2.me/submissions/a30b5e2b-4e01-4116-a37f-d5689d4c8f58

import Theorems.hex_71.hex_ce.Thm_Kyprianou_Ch03_upwardPassageProbabilityAndDrift
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.WithTop
import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06 AvramDividend.Classical
open scoped NNReal ENNReal Topology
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
        (fun w => w) P.completion) from hmap ▸ hm.aestronglyMeasurable)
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

private theorem extendedRightSlopeNonnegativeIffExponentV1
    (f : ℝ → ℝ) (d : WithBot ℝ) (h0 : f 0 = 0)
    (hmon : MonotoneOn (fun x : ℝ => f x / x) (Ioi 0))
    (hd : Tendsto (fun theta : ℝ => (((f theta - f 0) / theta : ℝ) : WithBot ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds d)) :
    0 ≤ d ↔ ∀ theta : ℝ, 0 ≤ theta → 0 ≤ f theta := by
  have ht : Tendsto (fun theta : ℝ => ((f theta / theta : ℝ) : WithBot ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds d) := by simpa only [h0, sub_zero] using hd
  have hpos : ∀ᶠ theta : ℝ in nhdsWithin 0 (Ioi 0), 0 < theta := self_mem_nhdsWithin
  have hne : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  constructor
  · intro h θ hθ
    rcases hθ.eq_or_lt with e | hp
    · simp [← e,h0]
    by_contra! hn
    have hb : ((f θ/θ : ℝ) : WithBot ℝ) < d :=
      lt_of_lt_of_le (WithBot.coe_lt_coe.mpr (div_neg_of_neg_of_pos hn hp)) h
    have hh : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), f θ/θ < f x/x := by
      filter_upwards [ht (eventually_gt_nhds hb)] with x hx
      exact WithBot.coe_lt_coe.mp hx
    have hLt : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), x < θ :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)
    obtain ⟨x, hx, hxx, hxθ⟩ := (hpos.and (hh.and hLt)).exists
    exact (not_lt_of_ge (hmon hx hp hxθ.le)) hxx
  · intro h
    by_contra! hn
    have hh : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), f x/x < 0 := by
      filter_upwards [ht (eventually_lt_nhds hn)] with x hx
      exact WithBot.coe_lt_coe.mp hx
    obtain ⟨x,hx,hxx⟩ := (hpos.and hh).exists
    exact (not_lt_of_ge (div_nonneg (h x hx.le) hx.le)) hxx


theorem solution
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (psi : ℝ → ℝ) (Phi0 : ℝ) (drift : WithBot ℝ)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hSpectralNegative : Pi (Ioi 0) = 0)
    (hNotNegativeSubordinator : ¬ ∀ᵐ w ∂P, Monotone (fun t : NNReal => -X t w))
    (hLaplace : ∀ theta : ℝ, 0 ≤ theta →
      (∫ w, Real.exp (theta * X 1 w) ∂P) = Real.exp (psi theta))
    (hPsi0 : psi 0 = 0)
    (hDerivative : Tendsto
      (fun theta : ℝ => (((psi theta - psi 0) / theta : ℝ) : WithBot ℝ))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds drift))
    (hPhi : 0 ≤ Phi0 ∧ psi Phi0 = 0 ∧
       ∀ theta : ℝ, 0 ≤ theta → psi theta = 0 → theta ≤ Phi0) :
    (Phi0 = 0 ↔ 0 ≤ drift) ∧ ∀ x : ℝ, 0 ≤ x →
      (P {w | ∃ t : NNReal, x < X t w}).toReal = Real.exp (-Phi0 * x) := by
  classical
  obtain ⟨F,L,hpath,hexp⟩ := snChapterSevenCompletedRepresentationV1
    P X b sigma2 Pi psi hX hTriplet hSpectralNegative hLaplace
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hNot : ¬ ∀ᵐ w ∂P.completion, Antitone (fun t : NNReal => L.X t w) := by
    intro h
    apply hNotNegativeSubordinator
    filter_upwards [h,hpath] with w hL hE
    intro s t hst
    exact neg_le_neg (show X t w ≤ X s w from calc
      X t w = L.X t w := (hE t).symm
      _ ≤ L.X s w := hL hst
      _ = X s w := hE s)
  obtain ⟨phi,hphi,hroot,hmax,hTail,_,hSign,_⟩ :=
    Kyprianou.Ch03.upwardPassageProbabilityAndDrift P.completion F L hNot
  have heq : phi = Phi0 := by
    apply le_antisymm (hPhi.2.2 phi hphi ((hexp phi hphi).symm.trans hroot))
    exact hmax Phi0 hPhi.1 ((hexp Phi0 hPhi.1).trans hPhi.2.1)
  have hc : ConvexOn ℝ (Ici (0 : ℝ)) psi :=
    (levy_laplace_exponent_convexOn_nonnegative L).congr (show EqOn L.ψ psi (Ici 0) from hexp)
  have hm : MonotoneOn (fun theta : ℝ => psi theta / theta) (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    simpa only [hPsi0,sub_zero] using hc.secant_mono (show (0:ℝ) ∈ Ici (0:ℝ) from show (0:ℝ) ≤ 0 from le_rfl)
      hx'.le hy'.le hx'.ne' hy'.ne' hxy
  have hS := extendedRightSlopeNonnegativeIffExponentV1 psi drift hPsi0 hm hDerivative
  constructor
  · rw [← heq,hSign]
    exact ⟨fun h => hS.mpr (fun t ht => hexp t ht ▸ h t ht),
      fun h t ht => (hexp t ht).symm ▸ hS.mp h t ht⟩
  · intro x hx
    let tau := Kyprianou.Ch03.firstHittingTime L.X (Ioi x)
    have hh (w : NullMeasurableSpace Omega P) : tau w ≠ ⊤ → ∃ u : NNReal, tau w = (u : WithTop NNReal) :=
      fun h => by obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp h; exact ⟨u,hu.symm⟩
    let finiteTime (w : NullMeasurableSpace Omega P) : NNReal :=
      if h : tau w ≠ ⊤ then Classical.choose (hh w h) else 0
    have ht0 := hTail x hx finiteTime (fun w h => by
      have hp : tau w ≠ ⊤ := by simpa [tau] using h
      change tau w = (finiteTime w : WithTop NNReal)
      dsimp only [finiteTime]
      rw [dif_pos hp]
      exact Classical.choose_spec (hh w hp))
    have htcomp : (P.completion {w : NullMeasurableSpace Omega P | tau w ≠ ⊤}).toReal =
        Real.exp (-phi*x) := by simpa [tau] using ht0
    have eMeasure : P {w : Omega | tau w ≠ ⊤} =
        P.completion {w : NullMeasurableSpace Omega P | tau w ≠ ⊤} := rfl
    have ht := (congrArg ENNReal.toReal eMeasure).trans htcomp
    rw [heq] at ht
    have hEq : {w : Omega | ∃ t : NNReal, x < X t w} =ᵐ[P]
        {w : Omega | tau w ≠ ⊤} := by
      filter_upwards [hpath,hX.2.1] with w hw hz
      have htau : tau w ≠ ⊤ ↔ ∃ t : NNReal, 0 < t ∧ x < L.X t w := by
        change Kyprianou.Ch03.firstHittingTime L.X (Ioi x) w ≠ ⊤ ↔ _
        rw [← lt_top_iff_ne_top]
        change sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | 0 < t ∧ x < L.X t w}) < ⊤ ↔ _
        rw [sInf_lt_iff]
        constructor
        · rintro ⟨u,⟨t,ht,rfl⟩,_⟩
          exact ⟨t,ht⟩
        · rintro ⟨t,ht⟩
          exact ⟨(t : WithTop NNReal),⟨t,ht,rfl⟩,WithTop.coe_lt_top t⟩
      apply propext
      change (∃ t : NNReal, x < X t w) ↔ tau w ≠ ⊤
      rw [htau]
      constructor
      · rintro ⟨t,h⟩
        have hp : 0 < t := by
          exact pos_of_ne_zero (fun ht => by rw [ht,hz] at h; exact (not_lt_of_ge hx) h)
        exact ⟨t,hp,(hw t).symm ▸ h⟩
      · rintro ⟨t,_,h⟩
        exact ⟨t,hw t ▸ h⟩
    have hp := measure_congr hEq
    exact (congrArg ENNReal.toReal hp).trans ht
