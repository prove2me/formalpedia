-- Prove2me | solution 1 for GlobalTheory.SqLift.DPStep.idl_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:41:00.041719+00:00
-- url     : https://prove2.me/submissions/387fdfa4-e769-4ccc-9f0d-488b48db9938

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_bd.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStepNilExp
import Theorems.hex_a9.hex_96.Thm_GlobalTheory_SqLift_DPStep_prod_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SqLift GlobalTheory.SqLift.DPStep
variable {R : Type} [CommRing R] {I : Ideal R}
namespace GlobalTheory.SqLift.DPStep
theorem _root_.solution (κ : DividedPowers I) (N : ℕ) : idl κ (N + 1) ≤ I := by
  refine Ideal.span_le.2 ?_
  rintro x ⟨l, hl, hs, rfl⟩
  exact prod_mem κ l hl (by omega)
end GlobalTheory.SqLift.DPStep
