-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeConj.form_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:29:11.888291+00:00
-- url     : https://prove2.me/submissions/84702982-73d9-4cb4-bf37-723d2f692f92

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeConj
variable {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeConj
theorem _root_.solution (Hm : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℂ) :
    a ⬝ᵥ (Hm.map (starRingEnd ℂ)).mulVec (star b) =
      starRingEnd ℂ (star a ⬝ᵥ Hm.mulVec (star (star b))) := by
  simp [dotProduct, Matrix.mulVec, map_sum, map_mul]
end GlobalTheory.CompanionTheory.Ar.HodgeConj
