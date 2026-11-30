-- Prove2me | Definitions.hex_09.hex_88.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsTateTwistSectionsEquivLocallyConstant
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsTateTwistSectionsEquivLocallyConstant
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T23:02:03.063133+00:00
-- url     : https://prove2.me/theorems/098853c7-d7d2-5e10-b711-9b0e71232a4a
-- title:
--   Exists Tate Twist Sections Equiv Locally Constant
-- statement:
--   Definitions and structural lemmas for Exists Tate Twist Sections Equiv Locally Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsTateTwistSectionsEquivLocallyConstant.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_9c.hex_22.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_LocallyExactCech
import Definitions.hex_5f.hex_f7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_EtaleProperBaseChange
import Definitions.hex_c7.hex_1d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_A6supp
import Definitions.hex_40.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_TateTwistSectionsLocallyGenerated
import Definitions.hex_6d.hex_6e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyHoldsOfForallAndMonoAndInterAndPullback
import Definitions.hex_bf.hex_b0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleLocallyHoldsOfPointwiseCoverOrAffineLocal
import Definitions.hex_fc.hex_cc.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TateTwistGeneratorOfPrimitiveRootAndRootsEtaleLo
import Definitions.hex_8f.hex_21.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ContinuousSectionsBijectiveAdditiveNatural
import Definitions.hex_53.hex_a8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ConstantSheafCyclicGeneratorOfOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace UpperTheory.Cb.SecLc
open UpperTheory.Et
variable {R : Type} [CommRing R]
abbrev Rel (M N : PMod R) {U : Scheme.{0}} (g : sec M U) (h : sec N U) (y : sec M U)
    (z : sec N U) : Prop :=
  LocT Scheme.etaleTopology U fun _ k => ∃ c : ℕ, rs M k y = c • rs M k g ∧ rs N k z = c • rs N k h
end UpperTheory.Cb.SecLc


