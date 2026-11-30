-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.sLoc_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:08:15.084382+00:00
-- url     : https://prove2.me/submissions/7a6f210e-1732-4db5-b2c0-c1d563ef72fc

import Definitions.hex_23.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_MeasurableSetSimplex
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
import Definitions.hex_a4.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_Assemble
import Theorems.hex_64.hex_bf.Thm_PositivityTheory_KB_LocalOverlapAverage_cs_bound
import Theorems.hex_8b.hex_1c.Thm_PositivityTheory_KB_LocalOverlapAverage_ofReal_norm_sq
import Theorems.hex_c0.hex_cc.Thm_PositivityTheory_KB_LocalOverlapAverage_actEq_apply
import Theorems.hex_66.hex_d6.Thm_PositivityTheory_KB_LocalOverlapAverage_ball_pos
import Theorems.hex_75.hex_51.Thm_PositivityTheory_KB_LocalOverlapAverage_cont_fr
import Theorems.hex_6d.hex_03.Thm_PositivityTheory_KB_LocalOverlapAverage_cont_ofS
import Theorems.hex_8a.hex_ad.Thm_PositivityTheory_KB_LocalOverlapAverage_fr_mul
import Theorems.hex_15.hex_f1.Thm_PositivityTheory_KB_LocalOverlapAverage_intP_inv
import Theorems.hex_01.hex_ee.Thm_PositivityTheory_KB_LocalOverlapAverage_isCompact_kset
import Theorems.hex_47.hex_6d.Thm_PositivityTheory_KB_LocalOverlapAverage_kset_sub
import Theorems.hex_f4.hex_7b.Thm_PositivityTheory_KB_LocalOverlapAverage_ofS_lat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.KB.LocalOverlapAverage.actEq_apply


section
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped ENNReal NNReal
namespace PositivityTheory.KB.LocalOverlapAverage
private theorem integral_abs_intS_actL_le_mul_sqrt_integral (hS : SimpBd) (hU : Unfold) (hDi : Discr) (hO : OverlapG)
    {L : Type} [Field L] [NumberField L] {N k : ℕ} (hN : 1 ≤ N) (d : Dom L N)
    (μ : Measure (HS L N)) [μ.IsAddHaarMeasure] (B : Set (HS L N)) (hB : IsCompact B)
    (hBP : B ⊆ Pos L N) (h : Fin (k + 2) → Gp L N) :
    ∃ C : ℝ, ∀ ω : Form (HS L N) (k + 1), ContinuousOn ω (Pos L N) →
      (∀ γ : Gm L N, FInv ω (emb L N γ)) → (∀ s : InfinitePlace L → ℂˣ, FInv ω (scal L N s)) →
      IntegrableOn (fun x : Sp L N => ‖fr ω (ofS L N x)‖ ^ 2) d.D d.μ →
      ∫ y : Fin (k + 2) → HS L N, |intS ω (fun j => actL (h j) (y j))|
          ∂(Measure.pi fun _ => nrm μ B)
        ≤ C * √(∫ x in d.D, ‖fr ω (ofS L N x)‖ ^ 2 ∂d.μ) := by
  obtain ⟨C₁, hC₁⟩ := hS (HS L N) μ (k + 1) (fun j => actEq (h j)) B hB
  have hKeq : Kset (fun j => ((actEq (h j) : HS L N ≃L[ℝ] HS L N) : HS L N →L[ℝ] HS L N)) B
      = Kset (fun j => actL (h j)) B := by
    congr 1
  have hKP : Kset (fun j => actL (h j)) B ⊆ Pos L N := kset_sub h hBP
  have hKc : IsCompact (Kset (fun j => actL (h j)) B) := isCompact_kset _ hB
  obtain ⟨C₂, K', hC₂, hK'c, hC₂b⟩ := hU L N (k + 1) hN d μ _ hKc hKP
  haveI := d.haar
  obtain ⟨M, hM⟩ := hO (Sp L N) (latS L N) d.μ d.D d.fund (hDi L N) K' hK'c
  refine ⟨max C₁ 0 * C₂.toReal * M * ((d.μ d.D) ^ (1 / 2 : ℝ)).toReal, ?_⟩
  intro ω hωc hΓ hsc hint
  have hωK : ContinuousOn ω (Kset (fun j => actL (h j)) B) := hωc.mono hKP
  obtain ⟨-, hbd⟩ := hC₁ ω (hKeq ▸ hωK)
  rw [hKeq] at hbd
  simp only [actEq_apply] at hbd
  have hfc : Continuous fun x : Sp L N => fr ω (ofS L N x) := (cont_fr ω hωc).comp cont_ofS
  set f : Sp L N → ℝ≥0∞ := fun x => (‖fr ω (ofS L N x)‖₊ : ℝ≥0∞) with hf
  have hfm : Measurable f := (ENNReal.continuous_coe.comp hfc.nnnorm).measurable
  have hfinv : ∀ γ ∈ latS L N, ∀ x : Sp L N, f (γ * x) = f x := by
    intro γ hγ x
    obtain ⟨A, hA⟩ := ofS_lat hγ
    simp only [hf, map_mul, hA, fr_mul ω _ _ (hΓ A)]
  have hOv := hM f hfm hfinv
  have hUn := hC₂b ω hωc hsc
  have hcs := cs_bound d.μ d.D f hfm.aemeasurable
  have hsq : ∫⁻ x in d.D, f x ^ 2 ∂d.μ
      = ENNReal.ofReal (∫ x in d.D, ‖fr ω (ofS L N x)‖ ^ 2 ∂d.μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity)]
    congr 1
    funext x
    rw [ofReal_norm_sq]
  set I := ∫ x in d.D, ‖fr ω (ofS L N x)‖ ^ 2 ∂d.μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => by positivity
  have hμD : d.μ d.D ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) d.fin.ne
  have hchain : ENNReal.ofReal (∫ y : Fin (k + 2) → HS L N, |intS ω (fun j => actL (h j) (y j))|
        ∂(Measure.pi fun _ => nrm μ B))
      ≤ ENNReal.ofReal (max C₁ 0) * (C₂ * (M * (ENNReal.ofReal I ^ (1 / 2 : ℝ)
          * d.μ d.D ^ (1 / 2 : ℝ)))) := by
    calc _ ≤ _ := hbd
      _ ≤ ENNReal.ofReal (max C₁ 0) * (C₂ * ∫⁻ x in K', f x ∂d.μ) := by
        gcongr
        exact le_max_left _ _
      _ ≤ ENNReal.ofReal (max C₁ 0) * (C₂ * (M * ∫⁻ x in d.D, f x ∂d.μ)) := by
        gcongr
      _ ≤ _ := by
        gcongr
        rw [← hsq]
        exact hcs
  have hR : ENNReal.ofReal (max C₁ 0) * (C₂ * (M * (ENNReal.ofReal I ^ (1 / 2 : ℝ)
          * d.μ d.D ^ (1 / 2 : ℝ))))
      = ENNReal.ofReal (max C₁ 0 * C₂.toReal * M * ((d.μ d.D) ^ (1 / 2 : ℝ)).toReal * √I) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hI0 (by norm_num), ← Real.sqrt_eq_rpow]
    rw [ENNReal.ofReal_mul, ENNReal.ofReal_mul, ENNReal.ofReal_mul, ENNReal.ofReal_mul,
      ENNReal.ofReal_toReal hC₂, ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hμD]
    · ring
    all_goals positivity
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hchain.trans_eq hR)
end PositivityTheory.KB.LocalOverlapAverage
end
end

set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage
namespace PositivityTheory.KB.LocalOverlapAverage
theorem _root_.solution (hA : AvgS) (hS : SimpBd) (hU : Unfold) (hDi : Discr) (hO : OverlapG) : SLoc := by
  intro L _ _ N k hN d z hz
  classical
  obtain ⟨r, hr, hrP⟩ := ball_pos (L := L) (N := N)
  set B : Set (HS L N) := Metric.closedBall ((one L N : HS L N)) r with hBdef
  have hB : IsCompact B := isCompact_closedBall _ _
  set μ : Measure (HS L N) := Measure.addHaar with hμ
  have hμB0 : μ B ≠ 0 := (Metric.measure_closedBall_pos μ _ hr).ne'
  have hμBt : μ B ≠ ⊤ := hB.measure_lt_top.ne
  haveI hP : IsProbabilityMeasure (nrm μ B) :=
    ⟨by simp [nrm, ENNReal.inv_mul_cancel hμB0 hμBt]⟩
  have h1B : ((one L N : HS L N)) ∈ B := Metric.mem_closedBall_self hr.le
  let e : HS L N → ↑(Pos L N) := fun x => if hx : x ∈ Pos L N then ⟨x, hx⟩ else one L N
  have hcoe : ∀ x ∈ Pos L N, ((e x : ↑(Pos L N)) : HS L N) = x := by
    intro x hx
    simp [e, hx]
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin (k + 2) => nrm μ B), ∀ j, x j ∈ B := by
    rw [Filter.eventually_all]
    intro j
    have h0 : ∀ᵐ y ∂(nrm μ B), y ∈ B := by
      unfold nrm
      exact Measure.ae_smul_measure (ae_restrict_mem hB.measurableSet) _
    exact (Measure.tendsto_eval_ae_ae (i := j)).eventually h0
  have hKeq : ∀ h : Fin (k + 2) → Gp L N,
      Kset (fun j => ((actEq (h j) : HS L N ≃L[ℝ] HS L N) : HS L N →L[ℝ] HS L N)) B
        = Kset (fun j => actL (h j)) B := by
    intro h
    congr 1
  choose C hC using fun g : Fin (k + 1) → Gm L N =>
    integral_abs_intS_actL_le_mul_sqrt_integral hS hU hDi hO hN d μ B hB hrP (fun j => emb L N (Fin.partialProd g j))
  refine ⟨∑ g ∈ z.support, |z g| * C g, ?_⟩
  intro ω hgood hΓ hsc hint
  have hInv : Inv (emb L N) (intP ω) := fun g y => intP_inv ω (emb L N g) (hΓ g) y
  have hintg : ∀ (h : Fin (k + 2) → Gp L N) (b : Fin (k + 2) → Bool),
      Integrable (fun x : Fin (k + 2) → HS L N =>
        intP ω fun j => h j • if b j = true then e (x j) else one L N)
        (Measure.pi fun _ => nrm μ B) := by
    intro h b
    obtain ⟨C₁, hC₁⟩ := hS (HS L N) μ (k + 1) (fun j => actEq (h j)) B hB
    obtain ⟨hi, -⟩ := hC₁ ω ((hKeq h) ▸ hgood.1.mono (kset_sub h hrP))
    refine (hi b _ h1B).congr ?_
    filter_upwards [hae] with x hx
    show intS ω _ = intS ω _
    congr 1
    funext j
    rw [actEq_apply]
    show _ = actL (h j) ((if b j = true then e (x j) else one L N : ↑(Pos L N)) : HS L N)
    by_cases hb : b j = true
    · simp only [hb, if_true, hcoe _ (hrP (hx j))]
    · simp only [hb]
      rfl
  have hev := hA (Gm L N) (Gp L N) ↑(Pos L N) (HS L N) (emb L N) k (intP ω) (nrm μ B) e
    (one L N) hInv hgood.2 hintg z hz
  rw [hev]
  have key : ∀ g : Fin (k + 1) → Gm L N,
      |∫ x : Fin (k + 2) → HS L N, intP ω (fun j => emb L N (Fin.partialProd g j) • e (x j))
          ∂(Measure.pi fun _ => nrm μ B)|
        ≤ C g * √(∫ x in d.D, ‖fr ω (ofS L N x)‖ ^ 2 ∂d.μ) := by
    intro g
    calc _ ≤ ∫ x : Fin (k + 2) → HS L N,
          |intP ω (fun j => emb L N (Fin.partialProd g j) • e (x j))|
          ∂(Measure.pi fun _ => nrm μ B) := abs_integral_le_integral_abs
      _ = ∫ y : Fin (k + 2) → HS L N,
          |intS ω (fun j => actL (emb L N (Fin.partialProd g j)) (y j))|
          ∂(Measure.pi fun _ => nrm μ B) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with x hx
        show |intS ω _| = |intS ω _|
        congr 2
        funext j
        show actL _ ((e (x j) : ↑(Pos L N)) : HS L N) = _
        rw [hcoe _ (hrP (hx j))]
      _ ≤ _ := hC g ω hgood.1 hΓ hsc hint
  unfold Finsupp.sum
  calc _ ≤ ∑ g ∈ z.support, |z g * ∫ x : Fin (k + 2) → HS L N,
          intP ω (fun j => emb L N (Fin.partialProd g j) • e (x j))
          ∂(Measure.pi fun _ => nrm μ B)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ z.support, |z g| * (C g * √(∫ x in d.D, ‖fr ω (ofS L N x)‖ ^ 2 ∂d.μ)) := by
      gcongr with g hg
      rw [abs_mul]
      gcongr
      exact key g
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
end PositivityTheory.KB.LocalOverlapAverage
