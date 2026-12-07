-- Prove2me | solution 1 for GlobalTheory.T.vector_bundle_of_free_stalks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:44:41.750187+00:00
-- url     : https://prove2.me/submissions/75b52e4c-aea5-46f6-8934-c8a48306e333

import Mathlib
import Definitions.hex_d4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalks
import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalksStatement
import Theorems.hex_21.hex_f4.Thm_GlobalTheory_VB_isVB_of_basis_stalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsLocallyNoetherian X] (F : X.Modules) [GlobalTheory.QCoh.IsFiniteQC F] (r : ℕ), (∀ x : X, Nonempty (Module.Basis (Fin r) (X.presheaf.stalk x) (F.presheaf.stalk x :))) → IsVB F r := by
  first | exact @GlobalTheory.VB.isVB_of_basis_stalk | exact GlobalTheory.VB.isVB_of_basis_stalk | (intros; apply GlobalTheory.VB.isVB_of_basis_stalk <;> assumption)
end _root_.GlobalTheory.T
