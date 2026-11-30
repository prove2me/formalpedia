-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.UnitChart.aeval_scaled_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:03:33.160692+00:00
-- url     : https://prove2.me/submissions/fc0cafc4-0728-48d3-b954-b4fe25010bb1

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Theorems.hex_e6.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_mConeMap_homog
import Theorems.hex_45.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_aeval_scaled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
theorem _root_.solution (y : (Σ k, ι k) → Ω) (τ : K → Ω) {h : MRing ι} {d : K → ℕ}
    (hh : IsMultiHomog h d) :
    aeval (fun p : Σ k, ι k => y p * τ p.1) h = aeval y h * ∏ k, τ k ^ d k := by
  rw [aeval_scaled, mConeMap_homog y hh, map_mul, aeval_C, map_prod]
  simp only [map_pow, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
end GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
