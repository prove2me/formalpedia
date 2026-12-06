-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.dualP
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:00:36.216361+00:00
-- url     : https://prove2.me/submissions/02ea8ba4-39fc-44e2-928d-1deda9aaca31

import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Definitions.hex_8a.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_PsiVTrPairAddLeft
import Theorems.hex_a0.hex_6e.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isOpen_unitHerm__402b3c82eb13
import Theorems.hex_a3.hex_f0.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_exists_ballH_sub
import Theorems.hex_5d.hex_5f.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isCompact_perpH
import Theorems.hex_99.hex_b0.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_perpH_subset
import Theorems.hex_88.hex_2c.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_perp_bound
import Theorems.hex_b4.hex_f0.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_setIntegral_uu
import Theorems.hex_91.hex_53.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_setP_eq
import Theorems.hex_2b.hex_fa.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_vol_mul_vol_perp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
  PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open scoped TensorProduct Matrix
theorem solution : DualP := by
  intro F E _ _ _ _ _ σ M J n ψ v μv νv lam L₁ L₂ Φv g T h
  have := h.sdH.1
  obtain ⟨C₀, hC₀, hperp⟩ := perp_bound v σ h.cm h.chr n
  set B := {S : HermR (Fv F v) σ n | IsUnit (S : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)).det} with hBdef
  have hBo : IsOpen B := isOpen_unitHerm' σ n
  have hTB : T ∈ B := h.unit
  have hgc : ContinuousAt g T := (h.dens.1).continuousAt (hBo.mem_nhds hTB)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hU : {S | S ∈ B ∧ g S ∈ Metric.ball (g T) (ε / 2)} ∈ 𝓝 T :=
    Filter.inter_mem (hBo.mem_nhds hTB) (hgc.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε)))
  obtain ⟨r, hr, hsub⟩ := exists_ballH_sub hU
  refine ⟨max 1 (C₀ / r), fun R hR => ?_⟩
  have hR1 : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hR)
  have hCr : C₀ / R ≤ r := by
    rw [div_le_iff₀ hR1]
    have := (div_le_iff₀ hr).1 (le_trans (le_max_right _ _) hR)
    linarith
  set Λ := ballH v σ n R hR1.le with hΛdef
  set P := perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n)) with hPdef
  set C := {S : HermR (Fv F v) σ n | S - T ∈ P} with hCdef
  have hCsub : ∀ S ∈ C, S ∈ B ∧ g S ∈ Metric.ball (g T) (ε / 2) := fun S hS =>
    hsub S ((perpH_subset hC₀ hperp R hR1 hS).trans hCr)
  have hPc : IsCompact P := isCompact_perpH h.chr hC₀ hperp R hR1
  have hCc : IsCompact C := by
    have : C = (fun S => S - T) ⁻¹' P := rfl
    rw [this]; exact (Homeomorph.subRight T).isCompact_preimage.2 hPc
  have hνC : νv.real C = νv.real P := by
    have : C = (fun S => S + (-T)) ⁻¹' P := by ext S; simp [C, sub_eq_add_neg]
    simp only [Measure.real]
    rw [this, measure_preimage_add_right]
  have hvol : νv.real (Λ : Set (HermR (Fv F v) σ n)) * νv.real P = 1 := vol_mul_vol_perp h R hR1
  have hdens := h.dens.2 C hCc (fun S hS => (hCsub S hS).1)
  have hval : ∫ b in (Λ : Set (HermR (Fv F v) σ n)), uu σ J ψ v μv Φv T b ∂νv =
      ((νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) * ∫ b in C, g b ∂νv := by
    rw [setIntegral_uu h R hR1, setP_eq h, hdens]
  have hgi : IntegrableOn g C νv :=
    (h.dens.1.mono (fun S hS => (hCsub S hS).1)).integrableOn_compact hCc
  have hci : IntegrableOn (fun _ => g T) C νv := integrableOn_const hCc.measure_lt_top.ne
  have hdiff : ((νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) * ∫ b in C, g b ∂νv - g T =
      ((νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) * ∫ b in C, (g b - g T) ∂νv := by
    rw [integral_sub hgi hci, setIntegral_const, mul_sub, hνC, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, hvol, Complex.ofReal_one, one_mul]
  have hbound : ‖∫ b in C, (g b - g T) ∂νv‖ ≤ ε / 2 * νv.real C := by
    refine norm_setIntegral_le_of_norm_le_const hCc.measure_lt_top (fun S hS => ?_)
    have := (hCsub S hS).2
    rw [Metric.mem_ball, dist_eq_norm] at this
    exact this.le
  rw [dist_eq_norm]
  show ‖∫ b in (Λ : Set (HermR (Fv F v) σ n)), uu σ J ψ v μv Φv T b ∂νv - g T‖ < ε
  rw [hval, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg measureReal_nonneg]
  calc νv.real (Λ : Set (HermR (Fv F v) σ n)) * ‖∫ b in C, (g b - g T) ∂νv‖
      ≤ νv.real (Λ : Set (HermR (Fv F v) σ n)) * (ε / 2 * νv.real C) :=
        mul_le_mul_of_nonneg_left hbound measureReal_nonneg
    _ = ε / 2 * (νv.real (Λ : Set (HermR (Fv F v) σ n)) * νv.real P) := by rw [hνC]; ring
    _ = ε / 2 := by rw [hvol, mul_one]
    _ < ε := half_lt_self hε
