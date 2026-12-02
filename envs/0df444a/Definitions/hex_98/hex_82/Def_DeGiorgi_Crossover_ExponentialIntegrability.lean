-- Prove2me | Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
-- name    : DeGiorgi_Crossover_ExponentialIntegrability
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:33:32.446163+00:00
-- url     : https://prove2.me/theorems/98828f87-5385-54d3-9504-665989bcd7a2
-- title:
--   Exponential Integrability
-- statement:
--   Definitions and structural lemmas for Exponential Integrability, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_67.hex_bc.Thm_DeGiorgi_isSupersolution_memW1p
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
set_option maxHeartbeats 800000 in
omit [NeZero d] in
/-- Smooth cutoff: φ = 1 on closedBall 0 1, tsupport ⊆ ball 0 (7/6), range ⊆ [0,1].
    Used for the log gradient bound on rescaled cover balls. -/
lemma exists_unitBall_cutoff :
    ∃ (φ : E → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
      HasCompactSupport φ ∧
      tsupport φ ⊆ Metric.ball (0 : E) (7 / 6 : ℝ) ∧
      (∀ x ∈ Metric.closedBall (0 : E) 1, φ x = 1) ∧
      Set.range φ ⊆ Set.Icc (0 : ℝ) 1 := by
  have hK : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall 0 1
  have hΩ : IsOpen (Metric.ball (0 : E) (7 / 6 : ℝ)) := isOpen_ball
  have hKΩ : Metric.closedBall (0 : E) 1 ⊆ Metric.ball (0 : E) (7 / 6 : ℝ) :=
    Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 7 / 6)
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ E) (s := Metric.thickening δ (Metric.closedBall (0 : E) 1))
      (t := Metric.closedBall (0 : E) 1)
      isOpen_thickening isClosed_closedBall
      (self_subset_thickening hδ_pos (Metric.closedBall (0 : E) 1)) with
    ⟨η, hη_smooth, hη_range, hη_support, hη_one_iff⟩
  refine ⟨η, contMDiff_iff_contDiff.mp hη_smooth, ?_, ?_, ?_, hη_range⟩
  · apply HasCompactSupport.intro' (K := Metric.cthickening δ (Metric.closedBall (0 : E) 1))
    · exact (isCompact_closedBall 0 1).cthickening (r := δ)
    · exact isClosed_cthickening
    · intro x hx
      have hxt : x ∉ tsupport η := by
        intro hxt
        have hx_closure : x ∈ closure (Metric.thickening δ (Metric.closedBall (0 : E) 1)) := by
          rw [tsupport, hη_support] at hxt; exact hxt
        exact hx (Metric.closure_thickening_subset_cthickening δ _ hx_closure)
      exact image_eq_zero_of_notMem_tsupport hxt
  · rw [tsupport, hη_support]
    exact (Metric.closure_thickening_subset_cthickening δ _).trans hδΩ
  · intro x hx; exact (hη_one_iff x).1 hx
noncomputable def crossoverUnitBallCutoff : E → ℝ :=
  Classical.choose (exists_unitBall_cutoff (d := d))
omit [NeZero d] in
theorem crossoverUnitBallCutoff_spec :
    ContDiff ℝ (⊤ : ℕ∞) (crossoverUnitBallCutoff (d := d)) ∧
    HasCompactSupport (crossoverUnitBallCutoff (d := d)) ∧
    tsupport (crossoverUnitBallCutoff (d := d)) ⊆ Metric.ball (0 : E) (7 / 6 : ℝ) ∧
    (∀ x ∈ Metric.closedBall (0 : E) 1, crossoverUnitBallCutoff (d := d) x = 1) ∧
    Set.range (crossoverUnitBallCutoff (d := d)) ⊆ Set.Icc (0 : ℝ) 1 := by
  simpa [crossoverUnitBallCutoff] using
    (Classical.choose_spec (exists_unitBall_cutoff (d := d)))
omit [NeZero d] in
theorem exists_crossoverUnitBallCutoff_fderiv_bound :
    ∃ G : ℝ, 0 ≤ G ∧
      ∀ x, ‖fderiv ℝ (crossoverUnitBallCutoff (d := d)) x‖ ≤ G := by
  obtain ⟨hφ, hφ_cs, _, _, _⟩ := crossoverUnitBallCutoff_spec (d := d)
  obtain ⟨G, hG⟩ := (hφ_cs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hφ.continuous_fderiv (by simp))
  refine ⟨G, le_trans (norm_nonneg _) (hG 0), hG⟩
noncomputable def crossoverUnitBallCutoffFDerivBound : ℝ :=
  Classical.choose (exists_crossoverUnitBallCutoff_fderiv_bound (d := d))
noncomputable def regularizedLogAEMeasurable
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε) :
    AEMeasurable (regularizedLogFun (u := u) hε)
      (volume.restrict (Metric.ball (0 : E) 1)) := by
  let Ω : Set E := Metric.ball (0 : E) 1
  let hw_u : MemW1pWitness 2 u Ω :=
    (isSupersolution_memW1p hsuper).someWitness
  let hw_v : MemW1pWitness 2 (regularizedLogFun (u := u) hε) Ω := by
    simpa [Ω] using regularizedLogWitness (Ω := Ω) Metric.isOpen_ball hu_pos hw_u hε
  simpa [Ω] using hw_v.memLp.aestronglyMeasurable.aemeasurable
noncomputable def regularizedLogMeasurable
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε) : E → ℝ :=
  (regularizedLogAEMeasurable (d := d) (A := A) hu_pos hsuper hε).mk
    (regularizedLogFun (u := u) hε)
noncomputable def crossoverJNTheta (d : ℕ) [NeZero d] : ℝ :=
  24 * (2 : ℝ) ^ (d + 1) * (c_crossover' d * c_crossover_bmo_scale d)
noncomputable def crossoverJNKloc (d : ℕ) [NeZero d] : ℝ :=
  Real.exp (crossoverJNTheta d) * (1 + C_JN d)
noncomputable def crossoverJNKhalf (d : ℕ) [NeZero d] : ℝ :=
  (Nat.ceil ((97 : ℝ) ^ d) : ℝ) * crossoverJNKloc d
end DeGiorgi


