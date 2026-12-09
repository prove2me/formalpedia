-- Prove2me | solution 1 for Noba2021.Bridges.tripleBarrierHarmonicGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:36:05.832754+00:00
-- url     : https://prove2.me/submissions/b0f4a7b5-f322-44bb-8524-117589f71c81

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fa.hex_cd.Thm_Noba2021_Bridges_relativeBandExitClock
import Theorems.hex_d4.hex_e2.Thm_Noba2021_Bridges_stoppedRelativeBarrierHarmonic
import Theorems.hex_17.hex_ff.Thm_Noba2021_Bridges_smoothStoppedHarmonicGenerator
import Theorems.hex_d6.hex_13.Thm_Noba2021_Bridges_averageRetainsStoppedHarmonicLocally
import Theorems.hex_3e.hex_cb.Thm_Noba2021_Bridges_triplePositiveAverageRegularity
import Theorems.hex_3f.hex_7c.Thm_Noba2021_Bridges_positiveAverageRetainsClass
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Theorems.hex_64.hex_87.Thm_Noba2021_Bridges_positiveAverageGeneratorExact
import Theorems.hex_90.hex_e6.Thm_Noba2021_Bridges_stoppedCoordinateDominatedBySup
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (a q β δ ε : ℝ) (ha : 0 < a) (hq : 0 < q) (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε)
    (d e : ℝ → ℝ)
    (h₁ : Cline1 (v M q β a) d) (h₂ : ¬ BV M → Cline2 (v M q β a) d e)
    (hs : Slopes (v M q β a) β) (x : ℝ) (hx : δ ≤ x) (hxa : x+6*ε ≤ a-δ) :
    let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
    let H (y : ℝ) := generator M (v M q β a) d e y-q*v M q β a y
    A (A (A H)) x=0 := by
  dsimp only
  let w := v M q β a
  let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
  let L : ℝ≥0 := ⟨β,hβ.le⟩
  let V := A w
  let U := A V
  let G := A U
  let τ (ω : Ω) := min (firstAbove M.X δ ω) (firstAbove (fun t ω => -M.X t ω) δ ω)
  obtain ⟨hτ,hBand⟩ := Noba2021.Bridges.relativeBandExitClock M δ hδ
  obtain ⟨hV,hVS,hVL,_,_⟩ := Noba2021.Bridges.positiveAverageRetainsClass w β ε hβ hε hs
  obtain ⟨hU,hUS,hUL,_,_⟩ := Noba2021.Bridges.positiveAverageRetainsClass V β ε hβ hε hVS
  obtain ⟨_,hGL,hGc,_,B₂,B₃,hB₂,hB₃,hb₂,hb₃⟩ :=
    Noba2021.Bridges.triplePositiveAverageRegularity w β ε hβ hε hs
  have hwL : LipschitzWith L w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    change |w x-w y|≤β*|x-y|
    exact (Noba2021.Bridges.controlSlopeConsequences w β hβ.le hs).1 x y
  have hH (t : ℝ≥0) (ht : t≤1) :
      let σ (ω : Ω) := min (τ ω) (t:WithTop ℝ≥0)
      let S (ω : Ω) : ℝ≥0 := (σ ω).untopD 0
      G x=∫ ω, Real.exp (-q*(S ω:ℝ))*G (x+M.X (S ω) ω) ∂P := by
    dsimp only
    let σ (ω : Ω) := min (τ ω) (t:WithTop ℝ≥0)
    let S (ω : Ω) : ℝ≥0 := (σ ω).untopD 0
    let b (ω : Ω) := disc q (σ ω)
    have hσ : IsStoppingTime F σ := hτ.min_const t
    have hSm (ω : Ω) : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    have hST (ω : Ω) : S ω≤t := by
      cases hσ' : σ ω with
      | top => exact ((hSm ω) hσ').elim
      | coe r =>
        have H' : (r:WithTop ℝ≥0)≤(t:WithTop ℝ≥0) := hσ'.symm.trans_le (min_le_right _ _)
        simpa only [S,hσ',WithTop.untopD_coe] using WithTop.coe_le_coe.mp H'
    have hb : Measurable b := (Noba2021.Bridges.discountContinuous q hq).measurable.comp
      (hσ.measurable.mono hσ.measurableSpace_le le_rfl)
    have hb' (ω : Ω) : b ω=Real.exp (-q*(S ω:ℝ)) := if_neg (hSm ω)
    have hb₀ (ω : Ω) : 0≤b ω := by rw [hb']; positivity
    have hb₁ (ω : Ω) : b ω≤1 := by rw [hb',Real.exp_le_one_iff]; nlinarith [(S ω).coe_nonneg]
    obtain ⟨Z,hZm,hZE,hHarm⟩ := Noba2021.Bridges.stoppedRelativeBarrierHarmonic M hM a q β δ ha hq hδ t
    obtain ⟨hI,hV⟩ := Noba2021.Bridges.stoppedCoordinateDominatedBySup M hM 1
    have hZ : Integrable Z P := hI.abs.mono' hZm.aestronglyMeasurable (by
      filter_upwards [hZE,hV] with ω hz hv
      rw [Real.norm_eq_abs,hz]
      exact (hv _ ((hST ω).trans ht)).trans (le_abs_self _))
    let l := δ
    let r := a-δ
    have H₁ := Noba2021.Bridges.averageRetainsStoppedHarmonicLocally P w L hwL Z b hZm hZ hb hb₀ hb₁
      l r ε hε (fun y hy => (hHarm y hy).2)
    have H₂ := Noba2021.Bridges.averageRetainsStoppedHarmonicLocally P V L hVL Z b hZm hZ hb hb₀ hb₁
      l (r-2*ε) ε hε H₁
    have H₃ := Noba2021.Bridges.averageRetainsStoppedHarmonicLocally P U L hUL Z b hZm hZ hb hb₀ hb₁
      l (r-2*ε-2*ε) ε hε H₂
    have hh : x∈Icc l (r-2*ε-2*ε-2*ε) := ⟨hx,by change x≤a-δ-2*ε-2*ε-2*ε; linarith⟩
    refine (H₃ x hh).trans (integral_congr_ae ?_)
    filter_upwards [hZE] with ω hz
    change b ω*G (x+Z ω)=_
    rw [hb',hz]
  have hID := Noba2021.Bridges.smoothStoppedHarmonicGenerator M hM hBig G L hGL hGc
    B₂ B₃ hB₂ hB₃ hb₂ hb₃ τ hτ δ q x hδ hq.le (hBand.mono (fun _ h => h.2)) hH
  let H (y : ℝ) := generator M w d e y-q*w y
  have hVh := Noba2021.Bridges.positiveAverageGeneratorExact M hBig w d e h₁ h₂ L hwL q ε hε
  have hUh := Noba2021.Bridges.positiveAverageGeneratorExact M hBig V (deriv V) (deriv (deriv V))
    hV.1 (fun _ => hV) L hVL q ε hε
  have hGh := Noba2021.Bridges.positiveAverageGeneratorExact M hBig U (deriv U) (deriv (deriv U))
    hU.1 (fun _ => hU) L hUL q ε hε
  let J (f : ℝ → ℝ) (y : ℝ) := generator M f (deriv f) (deriv (deriv f)) y-q*f y
  have lt0 : 0≤x := hδ.le.trans hx
  have h1 (y : ℝ) (hy : 0≤y) : J V y=A H y := (hVh y hy).2
  have h2 (y : ℝ) (hy : 0≤y) : J U y=A (J V) y := (hUh y hy).2
  have h3 : J G x=A (J U) x := (hGh x lt0).2
  have hAcong (f g : ℝ → ℝ) (y : ℝ) (hy : 0≤y) (h : ∀ z≥0, f z=g z) : A f y=A g y := by
    unfold A
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith : ε≤2*ε)] at hs
    exact h _ (by linarith [hs.1])
  have heq : J G x=A (A (A H)) x := by
    rw [h3,hAcong (J U) (A (J V)) x lt0 h2]
    apply hAcong _ _ x lt0
    intro y hy
    exact hAcong _ _ y hy h1
  have hd : iteratedDeriv 2 G=deriv (deriv G) := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  rw [hd] at hID
  exact heq.symm.trans hID
