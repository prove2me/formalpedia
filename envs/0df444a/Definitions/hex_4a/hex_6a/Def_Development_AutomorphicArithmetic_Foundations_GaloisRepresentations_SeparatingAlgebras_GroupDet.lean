-- Prove2me | Definitions.hex_4a.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_GroupDet
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_GroupDet
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T18:20:42.291274+00:00
-- url     : https://prove2.me/theorems/4a6aa628-235c-5b87-9141-d2e283ef4f82
-- title:
--   Group Det
-- statement:
--   Definitions and structural lemmas for Group Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/GroupDet.lean

import Definitions.hex_00.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_GroupDetAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Gal.Gen
open Classical in
noncomputable def rho0 (H : Type) [Group H] [Fintype H] : H →* Matrix H H ℤ where
  toFun u := Matrix.of fun h g => if h = u * g then 1 else 0
  map_one' := by
    ext h g
    simp [Matrix.one_apply]
  map_mul' u v := by
    ext h g
    have e : ∀ x, (if h = u * x then (1 : ℤ) else 0) * (if x = v * g then 1 else 0)
        = if x = v * g then (if h = u * x then 1 else 0) else 0 := by
      intro x
      split_ifs <;> simp
    simp only [Matrix.mul_apply, Matrix.of_apply, e, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      mul_assoc]


