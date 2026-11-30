-- Prove2me | solution 1 for GlobalTheory.T.extend_line_bundle_factorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:24:53.473169+00:00
-- url     : https://prove2.me/submissions/9e0510d0-c046-4ead-8915-7b549f067dec

import Mathlib
import Definitions.hex_ee.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtendLineBundleFactorial
import Mathlib
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtendLineBundleFactorialStatement
import Theorems.hex_40.hex_c7.Thm_GlobalTheory_exists_lineBundle_extension_of_isDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X Y : Scheme.{0}) [IsLocallyNoetherian X] [CompactSpace X] (j : Y ⟶ X), IsOpenImmersion j → (∀ x : X, IsDomain (X.presheaf.stalk x)) → (∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) → ∀ L : LB Y, L.IsLB → ∃ L' : LB X, L'.IsLB ∧ LBIso (L'.pull j) L := by
  first | exact @GlobalTheory.exists_lineBundle_extension_of_isDomain | exact GlobalTheory.exists_lineBundle_extension_of_isDomain | (intros; apply GlobalTheory.exists_lineBundle_extension_of_isDomain <;> assumption)
end _root_.GlobalTheory.T
