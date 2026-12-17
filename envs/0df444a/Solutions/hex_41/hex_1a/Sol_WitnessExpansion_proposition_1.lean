-- Prove2me | solution 1 for WitnessExpansion.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T11:53:59.230359+00:00
-- url     : https://prove2.me/submissions/7c093dc0-26c6-4183-8163-544730dd567e

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

theorem haarProb_prob' {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ)) :
    IsProbabilityMeasure (haarProb G) := by
  constructor
  unfold haarProb
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure))
  simpa using this

theorem wexp_cont {D : Type} [Fintype D] [DecidableEq D] (O ρ : Matrix D D ℂ) :
    Continuous fun U : unitaryGroup D ℂ => wexp O U ρ := by
  unfold wexp
  have hU : Continuous fun U : unitaryGroup D ℂ => (U : Matrix D D ℂ) := continuous_subtype_val
  have : Continuous fun U : unitaryGroup D ℂ =>
      (star (U : Matrix D D ℂ) * O * (U : Matrix D D ℂ) * ρ) :=
    (((continuous_star.comp hU).matrix_mul continuous_const).matrix_mul hU).matrix_mul continuous_const
  exact Complex.continuous_re.comp (this.matrix_trace)

open scoped MatrixOrder in
theorem trace_mul_nonneg_aux {D : Type} [Fintype D] [DecidableEq D] {A ρ : Matrix D D ℂ}
    (hA : A.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (A * ρ).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have h1 : (A * (star B * B)).trace = (B * A * Bᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_comm A, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [h1]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same B).trace_nonneg).1

theorem wexp_nonneg {D : Type} [Fintype D] [DecidableEq D] (O ρ : Matrix D D ℂ)
    (hO : O.PosSemidef) (hρ : ρ.PosSemidef) (U : unitaryGroup D ℂ) : 0 ≤ wexp O U ρ := by
  unfold wexp
  have h1 : (star (U : Matrix D D ℂ) * O * (U : Matrix D D ℂ)).PosSemidef := by
    have := hO.conjTranspose_mul_mul_same (U : Matrix D D ℂ)
    simpa [Matrix.star_eq_conjTranspose] using this
  exact trace_mul_nonneg_aux h1 hρ


theorem wexp_add_smul {D : Type} [Fintype D] [DecidableEq D] (O ρ τ σ : Matrix D D ℂ) (t : ℝ)
    (U : unitaryGroup D ℂ) (h : (((1 + t)⁻¹ : ℝ) : ℂ) • (ρ + (t : ℂ) • τ) = σ) (ht : 0 ≤ t) :
    wexp O U ρ = (1 + t) * wexp O U σ - t * wexp O U τ := by
  have h1 : ρ + (t : ℂ) • τ = (((1 + t : ℝ)) : ℂ) • σ := by
    rw [← h, smul_smul]
    have : ((1 + t : ℝ) : ℂ) * (((1 + t)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith)]; simp
    rw [this, one_smul]
  have h2 : ρ = (((1 + t : ℝ)) : ℂ) • σ - (t : ℂ) • τ := by
    rw [← h1]; abel
  unfold wexp
  rw [h2]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re]
  simp

theorem main {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ States D) (G : Subgroup (unitaryGroup D ℂ))
    (O : Matrix D D ℂ) (hO : O.PosSemidef) (α : ℕ) (hα : 1 ≤ α) (hC : 0 < weThreshold O G α F)
    (ρ : Matrix D D ℂ) (hρ : IsState ρ) :
    (((weNorm O G α ρ - weThreshold O G α F) / (2 * weThreshold O G α F) : ℝ) : EReal) ≤
      robustness F ρ := by
  haveI := haarProb_prob' G
  set C := weThreshold O G α F with hCdef
  have hbdd : BddAbove ((fun σ => weNorm O G α σ) '' F) := by
    by_contra hb
    have : C = 0 := by
      rw [hCdef]; unfold weThreshold; exact Real.sSup_of_not_bddAbove hb
    linarith
  have hαpos : (0 : ℝ) < α := by exact_mod_cast hα
  have hint : ∀ ξ : Matrix D D ℂ, ∀ k : ℕ, MeasureTheory.Integrable
      (fun U : unitaryGroup D ℂ => (wexp O U ξ) ^ k) (haarProb G) := fun ξ k =>
    ((wexp_cont O ξ).pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmom_nn : ∀ ξ, IsState ξ → 0 ≤ weMoment O G α ξ := fun ξ hξ =>
    integral_nonneg fun U => pow_nonneg (wexp_nonneg O ξ hO hξ.1 U) _
  unfold robustness
  refine le_sInf ?_
  rintro _ ⟨t, ⟨ht, τ, hτ, hσ⟩, rfl⟩
  set σ := (((1 + t)⁻¹ : ℝ) : ℂ) • (ρ + (t : ℂ) • τ) with hσdef
  have hτs := hF hτ
  have hσs := hF hσ
  have hle : ∀ U : unitaryGroup D ℂ, wexp O U ρ ≤ (1 + t) * wexp O U σ := by
    intro U
    have := wexp_add_smul O ρ τ σ t U hσdef.symm ht
    have h2 := wexp_nonneg O τ hO hτs.1 U
    nlinarith
  have hmom : weMoment O G α ρ ≤ (1 + t) ^ α * weMoment O G α σ := by
    unfold weMoment
    rw [← integral_const_mul]
    refine integral_mono (hint ρ α) ((hint σ α).const_mul _) fun U => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (wexp_nonneg O ρ hO hρ.1 U) (hle U) α
  have hnorm : weNorm O G α ρ ≤ (1 + t) * weNorm O G α σ := by
    unfold weNorm
    have h0 := hmom_nn ρ hρ
    have h1 := hmom_nn σ hσs
    calc weMoment O G α ρ ^ ((α : ℝ)⁻¹)
        ≤ ((1 + t) ^ α * weMoment O G α σ) ^ ((α : ℝ)⁻¹) :=
          Real.rpow_le_rpow h0 hmom (by positivity)
      _ = (1 + t) * weMoment O G α σ ^ ((α : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by positivity) h1, Real.pow_rpow_inv_natCast (by linarith) (by omega)]
  have hσC : weNorm O G α σ ≤ C := le_csSup hbdd ⟨σ, hσ, rfl⟩
  have hN : weNorm O G α ρ ≤ (1 + t) * C :=
    hnorm.trans (mul_le_mul_of_nonneg_left hσC (by linarith))
  rw [EReal.coe_le_coe_iff, div_le_iff₀ (by positivity)]
  nlinarith

end WitnessExpansion

theorem solution {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ WitnessExpansion.States D) (hFne : F.Nonempty) (hFc : Convex ℝ F)
    (G : Subgroup (Matrix.unitaryGroup D ℂ))
    (hG : IsClosed (G : Set (Matrix.unitaryGroup D ℂ))) (hGF : WitnessExpansion.IsFreeUnitaryGroup F G)
    (O : Matrix D D ℂ) (hO : O.PosSemidef) (α : ℕ) (hα : 1 ≤ α)
    (hC : 0 < WitnessExpansion.weThreshold O G α F)
    (ρ : Matrix D D ℂ) (hρ : WitnessExpansion.IsState ρ) :
    (((WitnessExpansion.weNorm O G α ρ - WitnessExpansion.weThreshold O G α F) /
      (2 * WitnessExpansion.weThreshold O G α F) : ℝ) : EReal) ≤
      WitnessExpansion.robustness F ρ :=
  WitnessExpansion.main F hF G O hO α hα hC ρ hρ

