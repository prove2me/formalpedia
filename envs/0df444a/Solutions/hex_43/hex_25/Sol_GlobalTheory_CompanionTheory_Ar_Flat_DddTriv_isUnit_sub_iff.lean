-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.isUnit_sub_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:16:42.092055+00:00
-- url     : https://prove2.me/submissions/d956e8cd-0a0e-481a-b17a-3f7c03357a00

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
theorem _root_.solution {R : Subring Ω} {a : Ω} (ha : a ∈ R) : IsUnit (⟨a, ha⟩ : R) ↔ UnitIn R a := by
  constructor
  · intro h
    obtain ⟨⟨u, hu⟩, hv⟩ := h.exists_right_inv
    have e : a * u = 1 := congrArg Subtype.val hv
    have h0 : a ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨h0, ha, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]
    exact hu
  · rintro ⟨h0, h1, h2⟩
    exact IsUnit.of_mul_eq_one (⟨a⁻¹, h2⟩ : R) (Subtype.ext (mul_inv_cancel₀ h0))
end GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
