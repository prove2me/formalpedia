-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.SumRoots.tens_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:01:20.05632+00:00
-- url     : https://prove2.me/submissions/6db51151-1e5f-4fed-ada1-d8932f35af3a

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilyFlatHermStatement
import Definitions.hex_37.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilyMultilinear
import Theorems.hex_db.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SumRoots_smooth_ofWeight
import Theorems.hex_35.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SumRoots_smooth_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.SumRoots
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Flat.SumRoots
theorem _root_.solution : ∀ (N : ℕ) (x : Fin N → HermLine ι), (∀ i, IsSmoothHerm (x i)) → IsSmoothHerm (tens N x)
  | 0, _, _ => smooth_ofWeight _ _ contDiffOn_const
  | N + 1, x, hx => smooth_tensor (solution N _ fun _ => hx _) (hx _)
end GlobalTheory.CompanionTheory.Ar.Flat.SumRoots
