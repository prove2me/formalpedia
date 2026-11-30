-- Prove2me | solution 1 for GlobalTheory.T.alg_indep_of_same_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:22:21.01399+00:00
-- url     : https://prove2.me/submissions/c78c8c58-516e-4245-bf82-1b23652e190b

import Mathlib
import Definitions.hex_1d.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgIndepOfSameAdjoin
import Mathlib
import Definitions.hex_fe.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgIndepOfSameAdjoinStatement
import Theorems.hex_b3.hex_54.Thm_GlobalTheory_CompanionTheory_FieldGen_algebraicIndependent_of_adjoin_eq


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
theorem _root_.solution : ∀ (K L J : Type) [Field K] [Field L] [Algebra K L] [Finite J] (x y : J → L), AlgebraicIndependent K x → IntermediateField.adjoin K (Set.range x) = IntermediateField.adjoin K (Set.range y) → AlgebraicIndependent K y := by
  first | exact @GlobalTheory.CompanionTheory.FieldGen.algebraicIndependent_of_adjoin_eq | exact GlobalTheory.CompanionTheory.FieldGen.algebraicIndependent_of_adjoin_eq | (intros; apply GlobalTheory.CompanionTheory.FieldGen.algebraicIndependent_of_adjoin_eq <;> assumption)
end _root_.GlobalTheory.T
