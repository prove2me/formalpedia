-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hodge_DimShift_h0__naturality_aaf2b31fca74
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:56.501524+00:00
-- url     : https://prove2.me/submissions/ce5fc7d2-ee22-48d0-bd42-1eadd4a7c9f0

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_72.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NaturalDegreeZeroHomologyIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.DimShift
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Hodge.DimShift
theorem _root_.solution {K L : CochainComplex (ModuleCat.{0} R) ℕ} (φ : K ⟶ L) :
    HomologicalComplex.homologyMap φ 0 ≫ h0ι L = h0ι K ≫ φ.f 0 := by
  unfold GlobalTheory.CompanionTheory.Hodge.DimShift.h0ι
  rw [← Category.assoc, CochainComplex.isoHomologyπ₀_inv_naturality, Category.assoc,
    HomologicalComplex.cyclesMap_i, Category.assoc]
end GlobalTheory.CompanionTheory.Hodge.DimShift
