-- Prove2me | solution 1 for RefractedLevy2010.example2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:45:00.128592+00:00
-- url     : https://prove2.me/submissions/891bcba6-6940-42c8-a463-200dc94d651d

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_23.hex_c2.Thm_RefractedLevy2010_dividends
import Theorems.hex_c9.hex_aa.Thm_RefractedLevy2010_Bridges_hyperExponentialDriverExponent
import Theorems.hex_f1.hex_97.Thm_RefractedLevy2010_Bridges_hyperExponentialRootFamilies
import Theorems.hex_24.hex_85.Thm_RefractedLevy2010_Bridges_hyperExponentialResidueExpansion
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Theorems.hex_9f.hex_e8.Thm_RefractedLevy2010_Bridges_scaleFromExponentialResidues
import Theorems.hex_fa.hex_50.Thm_RefractedLevy2010_Bridges_exponentialScaleTailCoefficient
import Theorems.hex_d8.hex_d3.Thm_RefractedLevy2010_Bridges_finiteDividendExact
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
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (n : ℕ) (c l : ℝ) (A α : Fin (n+1) → ℝ)
    (hl : 0 < l) (hc : δ < c)
    (hA : ∀ i, 0 < A i) (hα : ∀ i, 0 < α i)
    (hsum : ∑ i, A i = 1) (hdist : Function.Injective α)
    (hBV : X.BoundedVariation) (hdrift : X.drift = c)
    (hν : X.ν = volume.withDensity (fun y : ℝ => if y < 0 then
      ENNReal.ofReal (l * ∑ i, A i * α i * Real.exp (α i*y)) else 0))
    (hprofit : l * (∑ i, A i / α i) < c)
    (hx : 0 ≤ x) (hb : 0 ≤ b) :
    let ψ := hyperExponent c l A α
    (∀ θ ≥ (0 : ℝ), X.ψ θ = ψ θ) ∧
    ∃ θ ρ : Fin (n+2) → ℝ,
      Function.Injective θ ∧ Function.Injective ρ ∧
      θ 0 = p ∧ ρ 0 = r ∧
      (∀ i, i ≠ 0 → θ i < 0 ∧ ρ i < 0) ∧
      (∀ i j, θ i ≠ -α j ∧ ρ i ≠ -α j) ∧
      (∀ i, ψ (θ i) = q ∧ ψ (ρ i) - δ*ρ i = q) ∧
      (∀ i j, θ i ≠ ρ j) ∧
      (∀ t : ℝ, (∀ j, t ≠ -α j) →
        ((ψ t = q ↔ ∃ i, t = θ i) ∧
          (ψ t - δ*t = q ↔ ∃ i, t = ρ i))) ∧
      (∀ i, deriv ψ (θ i) ≠ 0 ∧ deriv ψ (ρ i) - δ ≠ 0) ∧
      let D := fun i => 1 / deriv ψ (θ i)
      let E := fun j => 1 / (deriv ψ (ρ j) - δ)
      let F := r * ∑ i, D i * θ i * Real.exp (θ i*b) / (r-θ i)
      (∀ t ≥ (0 : ℝ), W t = ∑ i, D i * Real.exp (θ i*t)) ∧
      (∀ t ≥ (0 : ℝ), V t = ∑ j, E j * Real.exp (ρ j*t)) ∧
      0 < F ∧
      ((∑ i, E 0 / (ρ 0-θ i) * D i * θ i * Real.exp (θ i*b))/F -
        E 0 / ρ 0 = 0) ∧
      ENNReal.ofReal δ * occupation P U q (lower U 0) (Ioi b) =
        ENNReal.ofReal (if x ≤ b then (∑ i, D i * Real.exp (θ i*x))/F
          else δ/q + δ * ∑ j, ((∑ i, E j / (ρ j-θ i) * D i * θ i *
            Real.exp (θ i*b))/F - E j/ρ j)*Real.exp (ρ j*(x-b))) := by
  intro ψ
  have hX := Bridges.hyperExponentialDriverExponent X c l A α hl hA hα hsum hBV hdrift hν
  refine ⟨hX,?_⟩
  obtain ⟨hp0,hpr,_,_,_,hDT,_⟩ :=
    Bridges.rootTiltScalesAndTails X δ b q hδ hb hq W V hW hV p r hp hr
  have hr0 := hp0.trans hpr
  have hpq : ψ p = q := (hX p hp0.le).symm.trans hp.1.2
  have hrq : ψ r-δ*r = q := by
    change hyperExponent c l A α r-δ*r=q
    rw [← hX _ hr0.le]; exact hr.1.2
  obtain ⟨θ,ρ,hθ,hρ,ht0,hr00,hNeg,hPole,hR,hDisj,hAll,hDer⟩ :=
    Bridges.hyperExponentialRootFamilies c l δ q p r A α hc hδ.1 hl hq hA hα hsum hdist
      hp0 hr0 hpq hrq
  refine ⟨θ,ρ,hθ,hρ,ht0,hr00,hNeg,hPole,hR,hDisj,hAll,hDer,?_⟩
  intro D E F
  let χ := hyperExponent (c-δ) l A α
  have hχ : χ = fun t => ψ t-δ*t := by funext t; dsimp [χ,ψ,hyperExponent]; ring
  have hDχ (i : Fin (n+2)) : deriv χ (ρ i) = deriv ψ (ρ i)-δ := by
    rw [hχ,deriv_fun_sub]
    · simp
    · change DifferentiableAt ℝ (fun t => c*t-l+l*∑ j,A j*α j/(α j+t)) (ρ i)
      apply DifferentiableAt.add (by fun_prop)
      apply DifferentiableAt.const_mul
      apply DifferentiableAt.fun_sum
      intro j hj
      exact DifferentiableAt.fun_div (by fun_prop) (by fun_prop)
        (fun h => (hPole i j).2 (by linarith))
    · fun_prop
  have hResW := Bridges.hyperExponentialResidueExpansion c l q A α
    (hδ.1.trans hc) hl hq hA hα hsum θ hθ (fun i => ⟨fun j => (hPole i j).1,(hR i).1⟩)
  have hResV : ∀ t, (∀ j,t ≠ -α j) → (∀ i,t ≠ ρ i) →
      (χ t-q)⁻¹=∑ i,(deriv χ (ρ i))⁻¹/(t-ρ i) :=
    Bridges.hyperExponentialResidueExpansion (c-δ) l q A α
      (sub_pos.mpr hc) hl hq hA hα hsum ρ hρ (fun i => ⟨fun j => (hPole i j).2,by
        change χ (ρ i)=q
        rw [hχ]
        exact (hR i).2⟩)
  have htB (i : Fin (n+2)) : θ i ≤ p := by
    by_cases hi : i=0
    · simpa [hi,ht0]
    · exact (hNeg i hi).1.le.trans hp0.le
  have hrB (i : Fin (n+2)) : ρ i ≤ r := by
    by_cases hi : i=0
    · simpa [hi,hr00]
    · exact (hNeg i hi).2.le.trans hr0.le
  obtain ⟨β,hβ,hβq⟩ := Bridges.shiftedExponentCommonTail X δ q hδ hq.le
  let B := max β r
  have hBt (t : ℝ) (ht : B<t) : 0 ≤ t := (zero_le_one.trans (hβ.trans (le_max_left _ _))).trans ht.le
  have hBrt (t : ℝ) (ht : B<t) : r<t := (le_max_right β r).trans_lt ht
  have hBpole (t : ℝ) (ht : B<t) (i : Fin (n+1)) : t ≠ -α i := fun H =>
    (neg_lt_zero.mpr (hα i)).not_ge (H ▸ hBt t ht)
  have hWS : IsScale X.ψ q W := by
    refine ⟨hW.1,hW.2.1,hW.2.2.1,hW.2.2.2.1,?_⟩
    intro t ht H
    simpa only [neg_mul] using hW.2.2.2.2 t ht H
  have hWE : ∀ t≥0,W t=∑ i,D i*Real.exp (θ i*t) :=
    Bridges.scaleFromExponentialResidues W X.ψ q B hWS D θ (by
      intro t ht
      have hP (i : Fin (n+2)) := (htB i).trans_lt (hpr.trans (hBrt t ht))
      refine ⟨hBt t ht,(hβq t ((le_max_left _ _).trans ht.le)).2,hP,?_⟩
      rw [hX t (hBt t ht)]
      simpa only [D,one_div] using hResW t (hBpole t ht) (fun i => (hP i).ne'))
  have hVE : ∀ t≥0,V t=∑ j,E j*Real.exp (ρ j*t) :=
    Bridges.scaleFromExponentialResidues V (fun t => X.ψ t-δ*t) q B hV E ρ (by
      intro t ht
      have hP (i : Fin (n+2)) := (hrB i).trans_lt (hBrt t ht)
      refine ⟨hBt t ht,(hβq t ((le_max_left _ _).trans ht.le)).1,hP,?_⟩
      change (X.ψ t-δ*t-q)⁻¹=_
      rw [hX t (hBt t ht),← show χ t=ψ t-δ*t from congrFun hχ t]
      simpa only [E,one_div,hDχ] using hResV t (hBpole t ht) (fun i => (hP i).ne'))
  have hFE : F = r * Real.exp (r*b) * tailLaplace (deriv W) r b :=
    (Bridges.exponentialScaleTailCoefficient D θ W hWE r b hb
      (fun i => (htB i).trans_lt hpr)).symm
  have hF : 0 < F := by rw [hFE]; exact mul_pos (mul_pos hr0 (Real.exp_pos _)) hDT
  have htNZ (i : Fin (n+2)) : θ i ≠ 0 := by
    by_cases H : i=0
    · simpa [H,ht0] using hp0.ne'
    · exact (hNeg i H).1.ne
  have hrNZ (i : Fin (n+2)) : ρ i ≠ 0 := by
    by_cases H : i=0
    · simpa [H,hr00] using hr0.ne'
    · exact (hNeg i H).2.ne
  have hCancel (i : Fin (n+2)) : δ*θ i*(∑ j,E j/(ρ j-θ i))=1 := by
    have H := hResV (θ i) (fun j => (hPole i j).1) (hDisj i)
    change (χ (θ i)-q)⁻¹ = _ at H
    have hχθ : χ (θ i)=q-δ*θ i := (congrFun hχ _).trans (congrArg (fun z => z-δ*θ i) (hR i).1)
    rw [hχθ,show q-δ*θ i-q = -(δ*θ i) by ring] at H
    have H' : ∑ j,E j/(ρ j-θ i) = (δ*θ i)⁻¹ := by
      have H' := congrArg Neg.neg H.symm
      rw [inv_neg,neg_neg] at H'
      rw [← Finset.sum_neg_distrib] at H'
      convert H' using 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [hDχ,← div_neg_eq_neg_div,neg_sub]
      simp only [E,one_div]
    rw [H',mul_inv_cancel₀ (mul_ne_zero hδ.1.ne' (htNZ i))]
  have hZero : ∑ j,E j/ρ j=1/q := by
    have hχ0 : χ 0=0 := by
      rw [hχ]
      change ψ 0 - δ*0=0
      rw [mul_zero,sub_zero]
      exact (hX 0 (by simp)).symm.trans (by simp [SpectrallyNegativeLevy.ψ,laplaceExponent])
    have H := hResV 0 (fun j => (neg_lt_zero.mpr (hα j)).ne') (fun i => (hrNZ i).symm)
    change (χ 0-q)⁻¹ = _ at H
    have H' := congrArg Neg.neg H.symm
    rw [hχ0,zero_sub,inv_neg,neg_neg,← Finset.sum_neg_distrib] at H'
    rw [one_div]
    convert H' using 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hDχ,← div_neg_eq_neg_div,neg_sub,sub_zero]
    simp only [E,one_div]
  have hP : ((∑ i,E 0/(ρ 0-θ i)*D i*θ i*Real.exp (θ i*b))/F-E 0/ρ 0)=0 := by
    have H : (∑ i,E 0/(ρ 0-θ i)*D i*θ i*Real.exp (θ i*b)) = E 0*(F/r) := by
      rw [hr00]
      change (∑ i,E 0/(r-θ i)*D i*θ i*Real.exp (θ i*b)) =
        E 0*((r*∑ i,D i*θ i*Real.exp (θ i*b)/(r-θ i))/r)
      rw [mul_div_cancel_left₀ _ hr0.ne',Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [H,hr00]
    field_simp [hF.ne',hr0.ne'] <;> ring
  refine ⟨hWE,hVE,hF,hP,?_⟩
  rw [(RefractedLevy2010.dividends X hcomplete δ hδ b x U hU q hq W V hW hV r hr hx hb).1]
  rw [Bridges.finiteDividendExact D θ E ρ δ q r b x F hδ.1 hq hb hx hDisj hrNZ
    W V hWE hVE hV.1 hFE hCancel hZero]
