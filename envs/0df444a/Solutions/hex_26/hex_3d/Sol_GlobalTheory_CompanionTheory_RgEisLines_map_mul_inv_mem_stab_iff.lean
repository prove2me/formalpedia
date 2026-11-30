-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisLines.map_mul_inv_mem_stab_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:31:57.308811+00:00
-- url     : https://prove2.me/submissions/6b7f602e-c3f8-4350-84e9-1f51c78b7476

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_5f.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVSmul
import Theorems.hex_73.hex_2b.Thm_GlobalTheory_CompanionTheory_RgEisLines_map_mem_stab_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisLines
variable {k R : Type} [Field k] [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.RgEisLines
theorem _root_.solution (φ : k →+* R) (hφ : Function.Injective φ) (B C : GL ι k) (i : ι) :
    Matrix.GeneralLinearGroup.map (n := ι) φ (C * B⁻¹) ∈ stab R ({i} : Set ι) ↔
      ∃ b : kˣ, (b : k) • (((C⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ Pi.single i 1) =
        ((B⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ Pi.single i 1 := by
  rw [GlobalTheory.CompanionTheory.RgEisLines.map_mem_stab_iff φ hφ]
  have hCC : ∀ v : ι → k, (C : Matrix ι ι k) *ᵥ (((C⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hCC' : ∀ v : ι → k, ((C⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ ((C : Matrix ι ι k) *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have hmul : ((C * B⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ Pi.single i 1 =
      (C : Matrix ι ι k) *ᵥ (((B⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ Pi.single i 1) := by
    rw [Units.val_mul, Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [hmul] at hb
    rw [← hCC' (((B⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ Pi.single i 1), hb, Matrix.mulVec_smul]
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [hmul, ← hb, Matrix.mulVec_smul, hCC]
end GlobalTheory.CompanionTheory.RgEisLines
