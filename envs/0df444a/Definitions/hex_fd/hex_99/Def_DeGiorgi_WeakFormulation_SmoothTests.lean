-- Prove2me | Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
-- name    : DeGiorgi_WeakFormulation_SmoothTests
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:54:44.944155+00:00
-- url     : https://prove2.me/theorems/fd99da57-025e-506a-913b-bb9d13631a2d
-- title:
--   Smooth Tests
-- statement:
--   Definitions and structural lemmas for Smooth Tests, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_32.hex_cd.Thm_DeGiorgi_HasWeakPartialDeriv_of_contDiff
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_5b.hex_79.Thm_DeGiorgi_MemW1pWitness_weakGrad_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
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
open MeasureTheory Filter
open scoped InnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
def IsSmoothTestOn (Ω : Set E) (u : E → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω
omit [NeZero d] in
theorem IsSmoothTestOn.zero
    {Ω : Set E} :
    IsSmoothTestOn Ω (fun _ : E => (0 : ℝ)) := by
  refine ⟨by simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E => (0 : ℝ))),
    HasCompactSupport.zero, by simp⟩
omit [NeZero d] in
theorem IsSmoothTestOn.add
    {Ω : Set E} {u v : E → ℝ}
    (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v) :
    IsSmoothTestOn Ω (fun x => u x + v x) := by
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, ?_⟩
  exact (tsupport_add u v).trans <| Set.union_subset hu.2.2 hv.2.2
omit [NeZero d] in
theorem IsSmoothTestOn.smul
    {Ω : Set E} (c : ℝ) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    IsSmoothTestOn Ω (fun x => c * u x) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [smul_eq_mul] using (contDiff_const.mul hu.1)
  · exact hu.2.1.smul_left (f := fun _ : E => c)
  · simpa [Pi.smul_apply, smul_eq_mul] using
      (tsupport_smul_subset_right (fun _ : E => c) u).trans hu.2.2
omit [NeZero d] in
theorem IsSmoothTestOn.sub
    {Ω : Set E} {u v : E → ℝ}
    (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v) :
    IsSmoothTestOn Ω (fun x => u x - v x) := by
  simpa [sub_eq_add_neg, Pi.smul_apply, smul_eq_mul] using hu.add (hv.smul (-1))
noncomputable def smoothGradField (u : E → ℝ) : E → E :=
  fun x => WithLp.toLp 2 fun i => (fderiv ℝ u x) (EuclideanSpace.single i 1)
noncomputable def smoothTestWitness
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    MemW1pWitness 2 u Ω where
  memLp := (hu.1.continuous.memLp_of_hasCompactSupport hu.2.1).restrict Ω
  weakGrad := smoothGradField u
  weakGrad_component_memLp := by
    intro i
    have hderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) :=
      (hu.1.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
    exact
      (hderiv_smooth.continuous.memLp_of_hasCompactSupport
        (hu.2.1.fderiv_apply (𝕜 := ℝ) _)).restrict Ω
  isWeakGrad := by
    intro i
    simpa [smoothGradField, PiLp.toLp_apply] using
      (HasWeakPartialDeriv.of_contDiff (Ω := Ω) (i := i) (f := u) hΩ
        (hu.1.of_le (by norm_cast)))
noncomputable def gradLpOfWitness
    {Ω : Set E} {u : E → ℝ} (hu : MemW1pWitness 2 u Ω) :
    MeasureTheory.Lp E 2 (volume.restrict Ω) :=
  hu.weakGrad_memLp.toLp hu.weakGrad
noncomputable def smoothFunToLp
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    MeasureTheory.Lp ℝ 2 (volume.restrict Ω) :=
  (smoothTestWitness hΩ hu).memLp.toLp u
noncomputable def smoothGradToLp
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    MeasureTheory.Lp E 2 (volume.restrict Ω) :=
  gradLpOfWitness (smoothTestWitness hΩ hu)
end DeGiorgi


