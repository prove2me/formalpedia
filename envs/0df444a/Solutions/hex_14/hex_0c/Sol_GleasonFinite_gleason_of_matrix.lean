-- Prove2me | solution 1 for GleasonFinite.gleason_of_matrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:31:32.607213+00:00
-- url     : https://prove2.me/submissions/13f27564-4e18-4cfb-8925-771b0d7f2135

module
public import Definitions.hex_59.hex_be.Def_GleasonFinite_Defs
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_40.hex_83.Def_GleasonFinite_Bridge
public import Theorems.hex_bf.hex_5e.Thm_GleasonFinite_reTr_eq
public import Theorems.hex_19.hex_a1.Thm_GleasonFinite_isPositive_iff
public import Theorems.hex_f7.hex_e0.Thm_GleasonFinite_trace_eq_re_of_isHermitian
public import Theorems.hex_68.hex_bc.Thm_Gleason_ProjectionPackage_ext_zero
public import Theorems.hex_67.hex_59.Thm_Gleason_ProjectionPackage_gleason_representation
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
attribute [local simp] Gleason.ProjectionPackage.ext_zero
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply
attribute [local simp] Gleason.conj_invSqrtTwo
attribute [local simp] Gleason.invSqrtTwo_im
attribute [local simp] Gleason.invSqrtTwo_re



set_option autoImplicit false
@[expose] public section
public section
open LeanEval.Analysis Module
open scoped ComplexOrder
open GleasonFinite
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]
namespace GleasonFinite
theorem _root_.solution (hdim : 3 ≤ finrank ℂ H) (f : FrameFunction H) :
    ∃! ρ : H →L[ℂ] H,
      ContinuousLinearMap.IsPositive ρ ∧
      reTr ρ = 1 ∧
      ∀ P : H →L[ℂ] H, IsOrthProj P → f.μ P = reTr (ρ * P) := by
  obtain ⟨σ, ⟨hpsd, htr, hrep⟩, huniq⟩ := (framePackage f).gleason_representation hdim
  refine ⟨toMat.symm σ, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [isPositive_iff, StarAlgEquiv.apply_symm_apply]
    exact hpsd
  · rw [reTr_eq, StarAlgEquiv.apply_symm_apply, htr, Complex.one_re]
  · intro P hP
    have h := hrep (toMat P) ((isOrthProj_iff P).1 hP)
    simp only [framePackage, StarAlgEquiv.symm_apply_apply] at h
    rw [h, reTr_eq, map_mul, StarAlgEquiv.apply_symm_apply]
  · rintro ρ ⟨hpos, htr1, hrep'⟩
    have hpsdρ : (toMat ρ).PosSemidef := (isPositive_iff ρ).1 hpos
    have hσ : toMat ρ = σ := by
      refine huniq (toMat ρ) ⟨hpsdρ, ?_, ?_⟩
      · rw [trace_eq_re_of_isHermitian hpsdρ.1, ← reTr_eq, htr1, Complex.ofReal_one]
      · intro M hM
        have hP : IsOrthProj (toMat.symm M) :=
          (isOrthProj_iff _).2 (by rwa [StarAlgEquiv.apply_symm_apply])
        change f.μ (toMat.symm M) = _
        rw [hrep' _ hP, reTr_eq, map_mul, StarAlgEquiv.apply_symm_apply]
    rw [← hσ, StarAlgEquiv.symm_apply_apply]
end GleasonFinite
