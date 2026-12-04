-- Prove2me | solution 1 for unitTimeLadderNormalisationDeterminesCharacteristicBoundaryV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:07:26.424483+00:00
-- url     : https://prove2.me/submissions/af1e0feb-e4d4-477e-a2c8-2857c0fd25b5

import Mathlib
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
import Theorems.hex_8e.hex_b1.Thm_noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (Lup Ldown : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown : IsAdmissibleLocalTimeAtMaximum P F (fun s w => -X s w) Ldown)
    (psi : ℝ → ℂ) (kappa kappaHat : ℂ → ℂ → ℂ)
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta))
    (hKappa : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Lup r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b))
    (hKappaHat : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Ldown r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappaHat a b))
    (hHol : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappa a) {b : ℂ | 0 < b.re})
    (hHolHat : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappaHat a) {b : ℂ | 0 < b.re})
    (hCon : ContinuousOn (fun ab : ℂ × ℂ => kappa ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hConHat : ContinuousOn (fun ab : ℂ × ℂ => kappaHat ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hScale : Real.log (∫ w, let t := inverseLocalTime Lup 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) *
      Real.log (∫ w, let t := inverseLocalTime Ldown 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) = 1) :
    ∀ θ : ℝ, kappa 0 (-Complex.I*(θ:ℂ)) * kappaHat 0 (Complex.I*(θ:ℂ)) = psi θ := by
  classical
  let p : ℝ := 1
  have hp : 0 < p := zero_lt_one
  obtain ⟨mu,hmu,hData⟩ := noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
    P p hp F X Lup Ldown hX hNonCompound hLup hLdown
  letI : IsProbabilityMeasure mu := hmu
  let Q := P.prod mu
  let F' (t : NNReal) := (F t).comap (Prod.fst : Omega × NNReal → Omega)
  let X' (t : NNReal) (z : Omega × NNReal) := X t z.1
  let LU (t : NNReal) (z : Omega × NNReal) := Lup t z.1
  let LV (t : NNReal) (z : Omega × NNReal) := Ldown t z.1
  let e (z : Omega × NNReal) := z.2
  obtain ⟨hX',hNC',hU',hV',he,hInd,hInt,hFub⟩ := hData
  have hCyl (D : Set Omega) : Q (Prod.fst ⁻¹' D) = P D := by
    have hEq : (Prod.fst : Omega × NNReal → Omega) ⁻¹' D = D ×ˢ (univ : Set NNReal) := by
      ext z
      simp
    change (P.prod mu) (Prod.fst ⁻¹' D) = P D
    rw [hEq,Measure.prod_prod,measure_univ,mul_one]
  have hPsi' : ∀ (t : NNReal) (theta : ℝ),
      (∫ z, Complex.exp (Complex.I * (↑(theta * X' t z) : ℂ)) ∂Q) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta) := by
    intro t theta
    exact (hInt (fun w => Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)))).trans (hPsi t theta)
  have hK' : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
    (∫ z, let t := inverseLocalTime LU r z
      if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
        b * (↑(runningMaximum X' (t.untopD 0) z) : ℂ))) ∂Q) =
      Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b) := by
    intro a b ha hb r
    exact (hInt (fun w => let t := inverseLocalTime Lup r w
      if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
        b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))))).trans (hKappa a b ha hb r)
  have hKH' : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
    (∫ z, let t := inverseLocalTime LV r z
      if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
        b * (↑(runningMaximum (fun s w => -X' s w) (t.untopD 0) z) : ℂ))) ∂Q) =
      Complex.exp (-(↑(r : ℝ) : ℂ)*kappaHat a b) := by
    intro a b ha hb r
    exact (hInt (fun w => let t := inverseLocalTime Ldown r w
      if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
        b * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))))).trans (hKappaHat a b ha hb r)
  have hKUp : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
    (∫ z, let t := inverseLocalTime LU r z
      if t = ⊤ then 0 else Complex.exp
        (-a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) -
          b * (↑(runningMaximum X' (t.untopD 0) z) : ℂ)) ∂Q) =
      Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b) := by
    intro a b ha hb r
    simpa only [neg_add,neg_mul,sub_eq_add_neg] using hK' a b ha hb r
  have hKDown : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
    (∫ z, let t := inverseLocalTime LV r z
      if t = ⊤ then 0 else Complex.exp
        (-a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) -
          b * (↑(runningMaximum (fun s w => -X' s w) (t.untopD 0) z) : ℂ)) ∂Q) =
      Complex.exp (-(↑(r : ℝ) : ℂ)*kappaHat a b) := by
    intro a b ha hb r
    simpa only [neg_add,neg_mul,sub_eq_add_neg] using hKH' a b ha hb r
  obtain ⟨_,_,_,_,_,_,_,c₁,c₂,_,_,hFrac₁,hFrac₂,_,hBound⟩ :=
    Kyprianou.Ch06.wienerHopfFactorisationAllFourPartsV2 Q X' F' LU LV e p psi kappa kappaHat
      hp hX' hNC' hU' hV' measurable_snd he hInd hPsi' hKUp hKDown hHol hHolHat hCon hConHat
  have hk₁ : kappa 1 0 = (c₁ : ℂ) := by
    rw [hFrac₁ 1 0 (by simp) (by simp)]
    simp
  have hk₂ : kappaHat 1 0 = (c₂ : ℂ) := by
    rw [hFrac₂ 1 0 (by simp) (by simp)]
    simp
  have hReal (Z : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
      (k : ℂ → ℂ → ℂ) (c : ℝ) (hk : k 1 0 = (c : ℂ))
      (hK : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime L r w
          if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum Z (t.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ)*k a b)) :
      (∫ w, let t := inverseLocalTime L 1 w
        if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) = Real.exp (-c) := by
    let f (w : Omega) : ℝ := let t := inverseLocalTime L 1 w
      if t = ⊤ then 0 else Real.exp (-((t.untopD 0 : NNReal):ℝ))
    have hF : (∫ w, (f w : ℂ) ∂P) = Complex.exp (-(c : ℂ)) := by
      have hh := hK 1 0 (by simp) (by simp) 1
      rw [hk] at hh
      convert hh using 1
      · apply integral_congr_ae
        filter_upwards [] with w
        dsimp only [f]
        split_ifs <;> simp [Complex.ofReal_exp]
      · simp
    have hi : (∫ w, (f w : ℂ) ∂P) = (((∫ w, f w ∂P) : ℝ) : ℂ) := by apply integral_ofReal
    rw [hi,← Complex.ofReal_neg,← Complex.ofReal_exp] at hF
    exact_mod_cast hF
  rw [hReal X Lup kappa c₁ hk₁ hKappa, hReal (fun s w => -X s w) Ldown kappaHat c₂ hk₂ hKappaHat,
    Real.log_exp,Real.log_exp,neg_mul_neg] at hScale
  intro θ
  simpa only [hScale,Complex.ofReal_one,one_mul] using (hBound θ).symm
