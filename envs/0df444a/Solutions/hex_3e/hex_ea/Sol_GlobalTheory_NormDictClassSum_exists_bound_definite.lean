-- Prove2me | solution 1 for GlobalTheory.NormDictClassSum.exists_bound_definite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:12:54.636353+00:00
-- url     : https://prove2.me/submissions/0c844558-aefd-478c-a739-ad6a8f0882a3

import Mathlib
import Definitions.hex_55.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacTheta
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_5e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointFinitePartEqRealOne
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_4d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDefiniteUnitaryQuotientEqClassSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.NormDictClassSum
open Formalism.MainNotions.StandardLattice Matrix
open scoped TensorProduct ComplexOrder MatrixOrder
theorem nbd_exists_bound_posDef_aux {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    ∃ R : ℝ, ∀ g : Matrix (Fin n) (Fin n) ℂ, gᴴ * G * g = G → ∀ i j, ‖g i j‖ ≤ R := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact ⟨0, fun g _ i => i.elim0⟩
  let f : (Fin n → ℂ) → ℝ := fun u => (star u ⬝ᵥ (G *ᵥ u)).re
  have hfc : Continuous f := by
    apply Complex.continuous_re.comp
    exact Continuous.dotProduct (continuous_id.star) (Continuous.matrix_mulVec continuous_const continuous_id)
  have hne : (Metric.sphere (0 : Fin n → ℂ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    rw [mem_sphere_zero_iff_norm]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp [pi_norm_const]
  obtain ⟨u0, hu0, hmin⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMinOn hne hfc.continuousOn
  have hu0ne : u0 ≠ 0 := by
    intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hu0; norm_num at hu0
  have hc : 0 < f u0 := by
    have := hG.dotProduct_mulVec_pos hu0ne
    exact (Complex.pos_iff.mp this).1
  set c := f u0
  have hlow : ∀ v : Fin n → ℂ, c * ‖v‖ ^ 2 ≤ f v := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp [f]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : Fin n → ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hu : u ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul]
      simp [hvn.ne']
    have h1 : c ≤ f u := hmin hu
    have hfu : f u = ‖v‖⁻¹ ^ 2 * f v := by
      simp only [f, u, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
      simp [smul_eq_mul]
      ring
    rw [hfu] at h1
    have : c * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ ^ 2 * f v * ‖v‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc c * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ ^ 2 * f v * ‖v‖ ^ 2 := this
      _ = f v := by field_simp
  refine ⟨Real.sqrt ((∑ j, ‖G j j‖) / c), ?_⟩
  intro g hg i j
  set v : Fin n → ℂ := fun k => g k j
  have hfv : f v = (G j j).re := by
    have : (gᴴ * G * g) j j = star v ⬝ᵥ (G *ᵥ v) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, v,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    simp only [f, ← this, hg]
  have hvi : ‖g i j‖ ≤ ‖v‖ := norm_le_pi_norm v i
  apply hvi.trans
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hc]
  have h2 := hlow v
  rw [hfv] at h2
  have h3 : (G j j).re ≤ ∑ j, ‖G j j‖ :=
    (Complex.re_le_norm _).trans (Finset.single_le_sum (f := fun j => ‖G j j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
  nlinarith

theorem solution {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef ∨ (-G).PosDef) :
    ∃ R : ℝ, ∀ g : Matrix (Fin n) (Fin n) ℂ, gᴴ * G * g = G → ∀ i j, ‖g i j‖ ≤ R := by
  rcases hG with h | h
  · exact nbd_exists_bound_posDef_aux h
  · obtain ⟨R, hR⟩ := nbd_exists_bound_posDef_aux h
    refine ⟨R, fun g hg => hR g ?_⟩
    rw [Matrix.mul_neg, Matrix.neg_mul, hg]
