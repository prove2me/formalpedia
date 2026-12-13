-- Prove2me | solution 1 for RefractedLevy2010.lemma20
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:48:17.862394+00:00
-- url     : https://prove2.me/submissions/27088c85-fb78-4d6d-bb69-b9f2cde9460a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d4.hex_2d.Thm_RefractedLevy2010_cor19
import Theorems.hex_1e.hex_d5.Thm_RefractedLevy2010_Bridges_completeRightFiltration
import Theorems.hex_a8.hex_a6.Thm_RefractedLevy2010_Bridges_strongApproxRootPairConvergence
import Theorems.hex_d9.hex_3f.Thm_RefractedLevy2010_Bridges_scalePairUOCConvergence
import Theorems.hex_4c.hex_82.Thm_RefractedLevy2010_Bridges_refractionHConvergence
import Theorems.hex_ed.hex_e0.Thm_RefractedLevy2010_Bridges_fullDensityPointwiseStrongApprox
import Theorems.hex_be.hex_ef.Thm_RefractedLevy2010_Bridges_fullDensityCompactUpperBound
import Theorems.hex_34.hex_7e.Thm_RefractedLevy2010_Bridges_occupationDensityIntervalConvergence
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (Wn Vn : ℕ → ℝ → ℝ) (pn rn : ℕ → ℝ)
    (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (hVn : ∀ n, IsScale (fun θ => (Xn n).ψ θ - δ*θ) q (Vn n))
    (hpn : ∀ n, IsRoot (Xn n).ψ q (pn n))
    (hrn : ∀ n, IsRoot (fun θ => (Xn n).ψ θ - δ*θ) q (rn n)) :
    (∀ᵐ y ∂volume, Tendsto
      (fun n => fullDensity (Wn n) (Vn n) δ b (pn n) (rn n) x y)
      atTop (𝓝 (fullDensity W V δ b p r x y))) ∧
    ∀ l u : ℝ, l ≤ u →
      Tendsto (fun n => occupation P (Un n) q (fun _ => ⊤) (Icc l u))
        atTop (𝓝 (∫⁻ y in Icc l u, ENNReal.ofReal (fullDensity W V δ b p r x y))) := by
  classical
  have hPoint := Bridges.fullDensityPointwiseStrongApprox X δ hδ hUBV 𝓕n Xn happrox
    b x q hq W V hW hV p r hp hr Wn Vn pn rn hWn hVn hpn hrn
  refine ⟨Eventually.of_forall hPoint,?_⟩
  intro l u _
  have hCm (A : Set Ω) (hA : P A = 0) : MeasurableSet A :=
    𝓕.le 0 A (hcomplete A hA)
  have hD (n : ℕ) : HasDensity P (Un n) q (fun _ => ⊤)
      (fullDensity (Wn n) (Vn n) δ b (pn n) (rn n) x) := by
    obtain ⟨G,iG,Y,hFG,hC,hYX,hσ,hν,hψ,hd⟩ :=
      Bridges.completeRightFiltration (Xn n) hCm
    letI : G.IsRightContinuous := iG
    have hYbv : Y.BoundedVariation := by
      simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using (happrox.1 n).1
    have hYs : Standing Y δ := ⟨(happrox.1 n).2.1, fun _ => by
      rw [hd]; exact (happrox.1 n).2.2 (happrox.1 n).1⟩
    have hUY : IsSolution Y δ b x (Un n) :=
      ⟨fun t => ((hUn n).1 t).mono (hFG t) le_rfl,(hUn n).2.1,by
        rw [hYX]; exact (hUn n).2.2⟩
    have hWY : IsScaleFunction Y q (Wn n) := by
      refine ⟨(hWn n).1,(hWn n).2.1,(hWn n).2.2.1,(hWn n).2.2.2.1,?_⟩
      rw [hψ]
      exact (hWn n).2.2.2.2
    exact RefractedLevy2010.cor19 Y hC δ hYs hYbv b x (Un n) hUY q hq
      (Wn n) (Vn n) hWY (by rw [hψ]; exact hVn n) (pn n) (rn n)
      (by rw [hψ]; exact hpn n) (by rw [hψ]; exact hrn n)
  obtain ⟨hP,hR,hp0,hpr,s,hs,hsr,hqs,hqsn,hExp⟩ :=
    Bridges.strongApproxRootPairConvergence X δ hδ hUBV 𝓕n Xn happrox q hq p r hp hr pn rn hpn hrn
  have hUniform := (Bridges.scalePairUOCConvergence X δ hδ hUBV 𝓕n Xn happrox
    q hq W V hW hV Wn Vn hWn hVn).2.2
  have hVu (a c : ℝ) (ha : 0 ≤ a) (_ : a ≤ c) :
      TendstoUniformlyOn Vn V atTop (Icc a c) :=
    (hUniform _ (fun _ hx => ha.trans hx.1) isCompact_Icc).2
  have hHead : Tendsto (fun n => h (Vn n) δ b (pn n) x) atTop (𝓝 (h V δ b p x)) :=
    Bridges.refractionHConvergence V Vn p pn δ b x hP hV.1 (fun n => (hVn n).1)
      hV.2.2.1 (fun n => (hVn n).2.2.1) hVu
  let A := |h V δ b p x * Real.exp (-p*b) * ((r-p)/p)| + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hCoeff : Tendsto
      (fun n => |h (Vn n) δ b (pn n) x * Real.exp (-pn n*b) * (rn n-pn n)/pn n|)
      atTop (𝓝 |h V δ b p x * Real.exp (-p*b) * ((r-p)/p)|) := by
    simpa only [mul_div_assoc, Pi.div_apply] using
      ((hHead.mul ((hP.neg.mul_const b).rexp)).mul ((hR.sub hP).div hP hp0.ne')).abs
  have hCn := ((tendsto_order.mp hCoeff).2 A (by dsimp [A]; linarith)).mono
    fun n H => H.le
  have hSIn : ∀ᶠ n in atTop, IntegrableOn (fun x => Real.exp (-s*x)*Wn n x) (Ioi 0) :=
    hqsn.mono fun n hn => by simpa only [neg_mul] using ((hWn n).2.2.2.2 s hs hn).1
  have hSL : Tendsto (fun n => ∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*Wn n x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x)) := by
    simp_rw [neg_mul]
    rw [(hW.2.2.2.2 s hs hqs).2]
    simp_rw [← neg_mul]
    refine ((hExp.sub_const q).inv₀ (sub_ne_zero.mpr hqs.ne')).congr' ?_
    filter_upwards [hqsn] with n hn
    simpa only [neg_mul] using ((hWn n).2.2.2.2 s hs hn).2.symm
  let M := |∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hM' : (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x) < M := by
    dsimp [M]; linarith [le_abs_self (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x)]
  have hMN := ((tendsto_order.mp hSL).2 M hM').mono fun n H => H.le
  have hXnpos (n : ℕ) : ¬ ((Xn n).BoundedVariation ∧ (Xn n).drift ≤ 0) :=
    fun H => (((happrox.1 n).2.1.trans ((happrox.1 n).2.2 H.1))).not_ge H.2
  obtain ⟨B,hB⟩ := Bridges.fullDensityCompactUpperBound 𝓕n Xn hXnpos q hq.le
    Wn Vn hWn δ b x l hδ.1 hVn pn rn r s hs hsr hR A M hA hM hCn hSIn hMN
  exact Bridges.occupationDensityIntervalConvergence P Un q l u
    (fullDensity W V δ b p r x)
    (fun n => fullDensity (Wn n) (Vn n) δ b (pn n) (rn n) x) hD hPoint B
    (hB.mono fun n hn y hy => hn y hy.1)
