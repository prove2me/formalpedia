-- Prove2me | solution 1 for GlobalTheory.T.cech_forms_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:51:56.070223+00:00
-- url     : https://prove2.me/submissions/fb30c898-9000-4248-8283-370874bebc98

import Mathlib
import Definitions.hex_00.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechFormsAddSmul
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_cc.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechFormsAddSmulStatement
import Theorems.hex_83.hex_12.Thm_GlobalTheory_CompanionTheory_OmCech_cechOmAdd_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type}
    (U : ι → X.Opens) (hU : iSup U = ⊤) (hUaff : ∀ (n : ℕ) (i : Fin (n + 1) → ι), IsAffineOpen (⨅ a, U (i a)))
    (a j : ℕ) (r : K) (x : CO q U a j), cechOmAdd q U hU hUaff a j (r • x) = r • cechOmAdd q U hU hUaff a j x := by
  first | exact @GlobalTheory.CompanionTheory.OmCech.cechOmAdd_smul | exact GlobalTheory.CompanionTheory.OmCech.cechOmAdd_smul | (intros; apply GlobalTheory.CompanionTheory.OmCech.cechOmAdd_smul <;> assumption)
end _root_.GlobalTheory.T
