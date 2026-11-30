-- Prove2me | solution 1 for GlobalTheory.T.exists_irreducible_subrep_with_groupAlgebra_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:07:05.845126+00:00
-- url     : https://prove2.me/submissions/3accebd7-93ec-4105-bd82-4520faf55af7

import Mathlib
import Definitions.hex_ab.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIrreducibleSubrepWithGroupAlgebraFixed
import Definitions.hex_27.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIrreducibleSubrepWithGroupAlgebraFixedStatement
import Theorems.hex_ae.hex_63.Thm_GlobalTheory_FixedVec_exists_irreducible_subrep_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G G' W : Type) [Group G] [Finite G] [Fintype G'] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W) (i : G' → G) (c : G' → ℂ) (x : W), x ≠ 0 → ∑ g, c g • ρ (i g) x = x → ∃ U : Subrepresentation ρ, FiniteDimensional ℂ U.toSubmodule ∧ U.toRepresentation.IsIrreducible ∧ ∃ y : U.toSubmodule, y ≠ 0 ∧ ∑ g, c g • U.toRepresentation (i g) y = y := by
  first | exact @GlobalTheory.FixedVec.exists_irreducible_subrep_fixed | exact GlobalTheory.FixedVec.exists_irreducible_subrep_fixed | (intros; apply GlobalTheory.FixedVec.exists_irreducible_subrep_fixed <;> assumption)
end _root_.GlobalTheory.T
