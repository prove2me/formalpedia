-- Prove2me | solution 1 for Auto.aux_multilinear_interpolation_endpointPolytope_sq_of_packed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:19:53.248219+00:00
-- url     : https://prove2.me/submissions/95c24ecf-c56a-4abc-b048-695501e4fe64

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_b6.hex_23.Thm_Auto_aux_targetExponent_eq
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
public import Theorems.hex_8d.hex_66.Thm_Auto_multilinear_interpolation_convexHull_Lp_sq
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {m : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite ν]
    (p : Fin (m + 1) → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hptop : ∀ i, p i ≠ ∞)
    (hpoly : (fun i ↦ ((p i)⁻¹).toReal) ∈ endpointPolytope (m + 1))
    (B : MultilinearMap ℂ (fun _ : Fin (m + 1) ↦ SimpleFunc X ℂ) (Lp ℂ 2 ν))
    (D : ℝ) (hD : 0 < D)
    (hendpointBox : ∀ i : Fin (m + 1),
      0 < endpointReciprocalVector (m + 1) i ∧
        endpointReciprocalVector (m + 1) i ≤ 1)
    (hendpointExponent : ∀ (π : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)),
      Auto.multilinearExponentOfReciprocal
          (fun j ↦ endpointReciprocalVector (m + 1) (π j)) i =
        mainEndpointExponent (m + 1) (π i))
    (hendpoint : ∀ (π : Equiv.Perm (Fin (m + 1)))
        (g : Fin (m + 1) → SimpleFunc X ℂ),
      (∀ i, Integrable (g i : X → ℂ) μ) →
        ‖B g‖ₑ ^ 2 ≤ ENNReal.ofReal D * ∏ i,
          eLpNorm (g i : X → ℂ) (mainEndpointExponent (m + 1) (π i)) μ ^ 2)
    (hzero : ∀ (u : Fin (m + 1) → ℝ), (∀ i, 0 < u i ∧ u i ≤ 1) →
      ∀ (g : Fin (m + 1) → SimpleFunc X ℂ) (i : Fin (m + 1)),
        eLpNorm (g i : X → ℂ) (Auto.multilinearExponentOfReciprocal u i) μ = 0 →
          ‖B g‖ₑ = 0)
    (g : Fin (m + 1) → SimpleFunc X ℂ)
    (hg : ∀ i, Integrable (g i : X → ℂ) μ) :
    ‖B g‖ₑ ^ 2 ≤ ENNReal.ofReal D * ∏ i,
      eLpNorm (g i : X → ℂ) (p i) μ ^ 2 := by
  let S : Set (Fin (m + 1) → ℝ) :=
    Set.range fun π : Equiv.Perm (Fin (m + 1)) ↦
      fun i ↦ endpointReciprocalVector (m + 1) (π i)
  have hSbox : ∀ u ∈ S, ∀ i, 0 < u i ∧ u i ≤ 1 := by
    rintro _ ⟨π, rfl⟩ i
    exact hendpointBox (π i)
  have hendpoint' : ∀ u ∈ S, ∀ r : Fin (m + 1) → SimpleFunc X ℂ,
      (∀ i, Integrable (r i : X → ℂ) μ) →
        ‖B r‖ₑ ^ 2 ≤ ENNReal.ofReal D * ∏ i,
          eLpNorm (r i : X → ℂ) (Auto.multilinearExponentOfReciprocal u i) μ ^ 2 := by
    rintro _ ⟨π, rfl⟩ r hr
    simpa only [hendpointExponent π] using hendpoint π r hr
  have hu : (fun i ↦ ((p i)⁻¹).toReal) ∈ convexHull ℝ S := by
    simpa only [S, endpointPolytope] using hpoly
  have hinterpolated :=
    Auto.multilinear_interpolation_convexHull_Lp_sq
      B D hD S hSbox hendpoint' hzero (fun i ↦ ((p i)⁻¹).toReal) hu g hg
  simpa only [aux_targetExponent_eq p hp hptop] using hinterpolated
end Auto
