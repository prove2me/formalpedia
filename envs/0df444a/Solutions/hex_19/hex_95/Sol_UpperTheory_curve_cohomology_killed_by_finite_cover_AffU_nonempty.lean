-- Prove2me | solution 1 for UpperTheory.curve_cohomology_killed_by_finite_cover.AffU.nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:43:35.954859+00:00
-- url     : https://prove2.me/submissions/c1dd6f2f-67c7-4443-a8fa-7e29e0d9eecf

import Mathlib
import Definitions.hex_59.hex_33.Def_Development_EtaleCohomology_EtaleSheaves_LeafKillCut
import Definitions.hex_3e.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProperLineCovers_CoverPf
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsMayerVietorisPreimageOfRestrictionsVanish
import Definitions.hex_b0.hex_69.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteExtPullbackIntegralClosureEqZero
import Definitions.hex_ea.hex_e9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteSurjectiveCurveCoverOfFunctionFieldE
import Definitions.hex_c0.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_CurveCohomologyKilledByFiniteCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.curve_cohomology_killed_by_finite_cover
namespace UpperTheory.curve_cohomology_killed_by_finite_cover
namespace AffU
theorem _root_.solution {C : Scheme.{0}} {k : ℕ} {W : C.Opens} (h : AffU k W) : Nonempty W := by
  induction h with
  | one U _ hn => exact hn
  | @succ k W U h hU hn ih =>
    obtain ⟨⟨x, hx⟩⟩ := ih
    exact ⟨⟨x, (le_sup_left : W ≤ W ⊔ U) hx⟩⟩
end AffU
end UpperTheory.curve_cohomology_killed_by_finite_cover
