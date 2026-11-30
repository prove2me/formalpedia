-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisLines.inv_mulVec_of_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:12:28.295792+00:00
-- url     : https://prove2.me/submissions/ee182354-a94d-4e72-8b57-11ab5a2bb992

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_5f.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVSmul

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
theorem _root_.solution (A : GL ι k) (b : kˣ) (u w : ι → k)
    (h : (A : Matrix ι ι k) *ᵥ u = (b : k) • w) :
    ((A⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ w = ((b⁻¹ : kˣ) : k) • u := by
  have h1 : ((A⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ ((A : Matrix ι ι k) *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at h1
  rw [← h1, smul_smul, Units.inv_mul, one_smul]
end GlobalTheory.CompanionTheory.RgEisLines
