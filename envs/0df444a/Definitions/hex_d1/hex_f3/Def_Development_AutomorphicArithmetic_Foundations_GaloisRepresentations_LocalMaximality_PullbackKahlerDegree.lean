-- Prove2me | Definitions.hex_d1.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PullbackKahlerDegree
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PullbackKahlerDegree
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:52:25.295632+00:00
-- url     : https://prove2.me/theorems/d1f39171-1af4-5a34-9254-794309b49eae
-- title:
--   Pullback Kahler Degree
-- statement:
--   Definitions and structural lemmas for Pullback Kahler Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PullbackKahlerDegree.lean

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_9d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTopDegreeCoefficientFormAndEqOnTopFormsStatement
import Definitions.hex_e4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct
set_option autoImplicit false
section Forms
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
end Forms
section Pr2
variable {K K' : Type} [Field K] [Field K'] [Algebra ℂ K] [Algebra ℂ K']
end Pr2
section Term
variable {K K' : Type} [Field K] [Field K'] [Algebra ℂ K] [Algebra ℂ K'] [Algebra K K'] [IsScalarTower ℂ K K']
end Term


