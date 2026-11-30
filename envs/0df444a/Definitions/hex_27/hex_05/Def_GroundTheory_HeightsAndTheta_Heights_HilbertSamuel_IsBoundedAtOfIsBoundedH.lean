-- Prove2me | Definitions.hex_27.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsBoundedAtOfIsBoundedH
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsBoundedAtOfIsBoundedH
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:58:09.093159+00:00
-- url     : https://prove2.me/theorems/27058702-b31d-57a0-9bc4-1f8279871c69
-- title:
--   Is Bounded At Of Is Bounded H
-- statement:
--   Definitions and structural lemmas for Is Bounded At Of Is Bounded H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsBoundedAtOfIsBoundedH.lean

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
section Objects
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
def IsBoundedAt (y : (Σ k, ι k) → Ω) (A : HermLine ι) (τ : ℕ) (c : ℝ) (s : Ω) (z : (Σ k, ι k) → ℂ) : Prop :=
  ∀ (dg dh : K → ℕ) (g h : MRing ι),
    IsMultiHomog g dg → IsMultiHomog h dh → (∀ k, (dg k : ℤ) = dh k + τ * A.a k) →
    aeval y g = s * aeval y h →
    ‖eval z (map (Int.castRingHom ℂ) g)‖ ≤ c * ‖eval z (map (Int.castRingHom ℂ) h)‖ * A.h z ^ τ
def secNormAt (y : (Σ k, ι k) → Ω) (A : HermLine ι) (τ : ℕ) (s : Ω) (z : (Σ k, ι k) → ℂ) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ IsBoundedAt y A τ c s z}
def sectionL2Norm (μ : Measure ((Σ k, ι k) → ℂ)) (y : (Σ k, ι k) → Ω) (A : HermLine ι) (τ : ℕ) (s : Ω) : ℝ :=
  Real.sqrt (∫ z, secNormAt y A τ s z ^ 2 ∂μ)
def IsZariskiDenseMeasure (P : Ideal (MRing ι)) (μ : Measure ((Σ k, ι k) → ℂ)) : Prop :=
  ∀ (d : K → ℕ) (f : MRingOver ℂ ι), IsMultiHomog f d → (∀ᵐ z ∂μ, eval z f = 0) →
    ∀ z ∈ mcPts P, eval z f = 0
end Objects
def SectionL2Lattice.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (A : HermLine ι),
    IsArithVar (mCoordIdeal y) (D + 1) → Birational y → ContinuousOn A.h {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} →
    ∀ μ : Measure ((Σ k, ι k) → ℂ), IsProbabilityMeasure μ → μ (mcPts (mCoordIdeal y))ᶜ = 0 →
      IsZariskiDenseMeasure (mCoordIdeal y) μ →
    ∃ (r : ℕ → ℕ) (φ : ∀ n : ℕ, chartLat y A.a n →+ EuclideanSpace ℝ (Fin (r n))),
      (∀ n, Function.Injective (φ n)) ∧
      (∀ n, DiscreteTopology (imageLattice (φ n))) ∧
      (∀ n [DiscreteTopology (imageLattice (φ n))], IsZLattice ℝ (imageLattice (φ n))) ∧
      (∀ (n : ℕ) (c : ℝ) (s : chartLat y A.a n), 0 ≤ c →
        IsBoundedH (mCoordIdeal y) y A n c (s : Ω) → ‖φ n s‖ ≤ c) ∧
      (∀ (n k : ℕ) (s : chartLat y A.a n) (t : chartLat y A.a k) (st : chartLat y A.a (n + k)),
        IsSmallH (mCoordIdeal y) y A k (t : Ω) → (st : Ω) = s * t → ‖φ (n + k) st‖ ≤ ‖φ n s‖) ∧
      (∃ C : ℝ, ∀ n : ℕ, (r n : ℝ) ≤ C * ((n : ℝ) + 1) ^ D) ∧
      ∀ (n : ℕ) (s : chartLat y A.a n), ‖φ n s‖ = sectionL2Norm μ y A n (s : Ω)
def natPtsMeasure : Measure ℂ :=
  Measure.sum fun j : ℕ => ((2 : ENNReal)⁻¹ ^ (j + 1)) • Measure.dirac ((j : ℂ) + 1)
def gridMeasure (J : Type) [Fintype J] : Measure (J → ℂ) :=
  Measure.pi fun _ => natPtsMeasure
theorem natPtsMeasure_univ : natPtsMeasure Set.univ = 1 := by
  rw [natPtsMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [show (fun j : ℕ => (2 : ENNReal)⁻¹ ^ (j + 1)) = fun j => 2⁻¹ * (2⁻¹) ^ j by
    funext j; rw [pow_succ, mul_comm]]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
instance : IsProbabilityMeasure natPtsMeasure := ⟨natPtsMeasure_univ⟩
instance (J : Type) [Fintype J] : IsProbabilityMeasure (gridMeasure J) := by
  unfold gridMeasure; infer_instance
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


