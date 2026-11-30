-- Prove2me | solution 1 for GlobalTheory.T.isRegularOnOpenUniformised_of_locally
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:25:46.470421+00:00
-- url     : https://prove2.me/submissions/b1479de8-eea3-4f20-9f06-2139a1df3de0

import Mathlib
import Definitions.hex_58.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularOnOpenUniformisedOfLocally
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_d4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularOnOpenUniformisedOfLocallyStatement
import Theorems.hex_94.hex_96.Thm_GlobalTheory_CechPer_isReg_of_locally


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), IsAbelianScheme A → ∀ (U : A.left.Opens) (k : (Fin g → ℂ) → ℂ), (∀ z ∈ pre u.ex U, ∃ W : A.left.Opens, W ≤ U ∧ z ∈ pre u.ex W ∧ IsReg u.ex W k) → IsReg u.ex U k := by
  first | exact @GlobalTheory.CechPer.isReg_of_locally | exact GlobalTheory.CechPer.isReg_of_locally | (intros; apply GlobalTheory.CechPer.isReg_of_locally <;> assumption)
end _root_.GlobalTheory.T
