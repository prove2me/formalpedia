-- Prove2me | solution 1 for GlobalTheory.T.char_zero_centre_of_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:32:43.325247+00:00
-- url     : https://prove2.me/submissions/617cc7d1-812f-4783-ab9e-3ecab9db759e

import Mathlib
import Definitions.hex_7d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroCentreOfComplex
import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_56.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroCentreOfComplexStatement
import Theorems.hex_ea.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_char_zero_centre_complex_point


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] (X : Scheme.{0}) (ξ : Sp Ω ⟶ X) (z : Spec (CommRingCat.of ℂ) ⟶ X) (h : genPt ξ ⤳ centre z), IsCptGen ξ → Char0 ξ ⟨centre z, h⟩ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.SncBase.char_zero_centre_complex_point | exact GlobalTheory.CompanionTheory.Ar.SncBase.char_zero_centre_complex_point | (intros; apply GlobalTheory.CompanionTheory.Ar.SncBase.char_zero_centre_complex_point <;> assumption)
end _root_.GlobalTheory.T
