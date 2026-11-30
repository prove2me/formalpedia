-- Prove2me | solution 1 for GlobalTheory.ThetaFn.eq_exT_of_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:05.033369+00:00
-- url     : https://prove2.me/submissions/b4c7a687-1a1c-409f-baea-7d900c79a10c

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_82.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsUniqueSecIsFnAt
import Theorems.hex_05.hex_8b.Thm_GlobalTheory_ThetaFn_isIso_snd_left
import Theorems.hex_ca.hex_f9.Thm_GlobalTheory_ThetaFn_exT_snd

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.ThetaFn
open CubeValues SymmetricSemicharacter
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
namespace GlobalTheory.ThetaFn
theorem _root_.solution {z : Fin g → ℂ} {y : Sp ℂ ⟶ (baseOver (Sp ℂ) ⊗ A).left}
    (hy : y ≫ (snd (baseOver (Sp ℂ)) A).left = (u.ex z).left) : y = exT u z := by
  have := isIso_snd_left (A := A) basePt
  rw [← cancel_mono (snd (baseOver (Sp ℂ)) A).left, hy, exT_snd]
end GlobalTheory.ThetaFn
