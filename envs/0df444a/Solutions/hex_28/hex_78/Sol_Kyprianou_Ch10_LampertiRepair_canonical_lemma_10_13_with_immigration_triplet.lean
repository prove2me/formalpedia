-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.canonical_lemma_10_13_with_immigration_triplet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:02:46.585908+00:00
-- url     : https://prove2.me/submissions/da61d627-47c3-483b-af19-da878f35c638

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Theorems.hex_5f.hex_5e.Thm_Kyprianou_Ch10_Grey_supercritical_iff_negative_mechanism_value
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_53.hex_4d.Thm_Kyprianou_Ch10_Grey_canonical_tilted_population_law
import Theorems.hex_11.hex_6e.Thm_Kyprianou_Ch10_Grey_canonical_cbi_family_from_positive_starts
import Theorems.hex_15.hex_7c.Thm_Kyprianou_Ch10_Grey_size_biased_cbi_laplace_positive_start
import Theorems.hex_21.hex_58.Thm_Kyprianou_Ch10_Grey_size_biased_immigration_triplet
import Theorems.hex_ae.hex_80.Thm_Kyprianou_Ch10_Grey_size_biased_immigration_equals_derivative_gap
import Theorems.hex_a6.hex_b2.Thm_Kyprianou_Ch10_Grey_finite_slope_iff_large_jump_first_moment

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
        HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
        HasIdentifiedMechanism Y T → T.killing = 0 →
        HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
        ∃ (I : Immigration.Parameters) (B : Immigration.CBIRaw (Time → Mass))
          (u : ℝ → Time → ℝ),
          Mechanism.HasCumulantODE u T ∧ B.state = (fun t p => p t) ∧
          I.drift = T.gaussianVariance ∧ I.jumps = T.jumps.withDensity (fun z : Time => (z : Mass)) ∧
          (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
          (∀ θ : Time, 0 < θ → Immigration.phi I θ =
            ENNReal.ofReal (deriv (fun r => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ) - ρ)) ∧
          Immigration.HasCBILaplace B I (fun t θ => Real.toNNReal (u t θ)) ∧
          ∀ x t : Time, 0 < x →
            (B.original x).map (fun p => fun s : Iic t => p s) =
              ((Y.law x).withDensity (populationDensity Y ρ x t)).map
                (fun w => fun s : Iic t => Y.process s.1 w) := by
  intro Ω m Y T ρ hB hM _ hT hk hρ hn
  classical
  obtain ⟨u,hu,hL⟩ := hT
  obtain ⟨I,hDrift,hJumps,hI⟩ := size_biased_immigration_triplet T
    ((finite_slope_iff_large_jump_first_moment T).mp ⟨ρ,hρ⟩)
  have hChoices : ∀ x : {x : Time // 0 < x}, ∃ P : ProbabilityMeasure (Time → Mass),
      (P : Measure (Time → Mass)) {p | p 0 = (x.1 : Mass)} = 1 ∧
      (∀ t : Time, (P : Measure (Time → Mass)).map (fun p => p t) =
        ((Y.law x.1).withDensity (populationDensity Y ρ x.1 t)).map (Y.process t)) ∧
      ∀ t : Time, (P : Measure (Time → Mass)).map (fun p => fun s : Iic t => p s) =
        ((Y.law x.1).withDensity (populationDensity Y ρ x.1 t)).map (fun w => fun s : Iic t => Y.process s.1 w) :=
    fun x => canonical_tilted_population_law Y T hB hM ⟨u,hu,hL⟩ hk ρ hρ hn x.1 x.2
  choose P hS hP hHist using hChoices
  let A : Time → ProbabilityMeasure (Time → Mass) := fun x =>
    if h : 0 < x then P ⟨x,h⟩ else P ⟨1,zero_lt_one⟩
  let U : Time → Time → Time := fun t θ => Real.toNNReal (u t θ)
  have ha (x : Time) (hx : 0 < x) : A x = P ⟨x,hx⟩ := dif_pos hx
  have h0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hnot : ¬SupercriticalMechanism (Mechanism.psi T) := by
    rintro ⟨r,hr,hneg⟩
    rw [tendsto_nhds_unique hr hρ] at hneg
    exact hneg.not_ge (EReal.coe_nonneg.mpr hn)
  have hψ (q : Time) : 0 ≤ Mechanism.psi T q := by
    by_contra! H
    have hq : 0 < q := by by_contra! h; rw [le_antisymm h zero_le,h0] at H; exact lt_irrefl _ H
    exact hnot ((supercritical_iff_negative_mechanism_value T hk).mpr ⟨q,hq,H⟩)
  have hU (s θ : Time) : U s θ ≤ θ := by
    have hD (r : ℝ) (hr : 0 < r) :
        HasDerivAt (fun r => u r θ) (-Mechanism.psi T (u r θ).toNNReal) r :=
      (hu.2 r hr.le θ).2.hasDerivAt (Ici_mem_nhds hr)
    have HV : AntitoneOn (fun r : ℝ => u r θ) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun r hr => (hu.2 r hr θ).2.continuousWithinAt) ?_ ?_
      · intro r hr
        rw [interior_Ici] at hr
        exact (hD r hr).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Ici] at hr
        rw [(hD r hr).deriv]
        exact neg_nonpos.mpr (hψ _)
    have HH : u s θ ≤ (θ : ℝ) :=
      (HV (show (0 : ℝ) ∈ Ici 0 by simp) (mem_Ici.mpr s.coe_nonneg) s.coe_nonneg).trans_eq (hu.1 θ)
    simpa [U,Real.toNNReal_coe] using Real.toNNReal_mono HH
  have hA (x : Time) (hx : 0 < x) (t θ : Time) :
      (∫⁻ p, expNegMass θ (p t) ∂(A x : Measure (Time → Mass))) =
        expNegMass (U t θ) (x : Mass) *
        Immigration.expNegExtended (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
          Immigration.phi I (U (t-Real.toNNReal s) θ) ∂volume) := by
    rw [ha x hx]
    let f := expNegMass θ
    have hf : Measurable f := by
      unfold f expNegMass
      exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
    calc
      _ = ∫⁻ z, f z ∂((P ⟨x,hx⟩ : Measure (Time → Mass)).map (fun p => p t)) :=
        (lintegral_map hf (measurable_pi_apply t)).symm
      _ = ∫⁻ w, f (Y.process t w) ∂((Y.law x).withDensity (populationDensity Y ρ x t)) := by
        rw [hP ⟨x,hx⟩ t,lintegral_map hf (Y.measurable_coordinate t)]
      _ = _ := size_biased_cbi_laplace_positive_start Y T u hu hL hk ρ hρ hn I hI x t θ hx
  obtain ⟨B,hB',hState,hP'⟩ := canonical_cbi_family_from_positive_starts A I U hU
    (fun x hx => by rw [ha x hx]; exact hS ⟨x,hx⟩) hA
  exact ⟨I,B,u,hu,hState,hDrift,hJumps,hI,
    fun θ hθ => (hI θ).trans (size_biased_immigration_equals_derivative_gap T ρ hρ θ hθ),
    hB',fun x t hx => by rw [hP' x hx,ha x hx]; exact hHist ⟨x,hx⟩ t⟩
