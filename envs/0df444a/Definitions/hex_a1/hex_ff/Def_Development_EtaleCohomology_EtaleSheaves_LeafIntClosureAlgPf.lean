-- Prove2me | Definitions.hex_a1.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafIntClosureAlgPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafIntClosureAlgPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:52:44.810164+00:00
-- url     : https://prove2.me/theorems/a1ff7b55-ed29-5ead-9e93-d23801e8fc7e
-- title:
--   Leaf Int Closure Alg Pf
-- statement:
--   Definitions and structural lemmas for Leaf Int Closure Alg Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIntClosureAlgPf.lean

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
namespace LateralTheory.E.LeafIntClosureAlgPf
open LateralTheory.E.LeafNormalModelPf
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L]
def LeafIntClFinite : Prop := ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] (u : L),
  Transcendental Ω u → FiniteDimensional (IntermediateField.adjoin Ω {u}) L →
    Module.Finite (Algebra.adjoin Ω {u}) (integralClosure (Algebra.adjoin Ω {u}) L)
end LateralTheory.E.LeafIntClosureAlgPf


