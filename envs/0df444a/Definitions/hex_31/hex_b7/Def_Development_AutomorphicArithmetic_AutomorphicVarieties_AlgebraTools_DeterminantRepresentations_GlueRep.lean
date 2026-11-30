-- Prove2me | Definitions.hex_31.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_GlueRep
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_GlueRep
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:44.275149+00:00
-- url     : https://prove2.me/theorems/31b7f8d7-b106-4885-acce-b2a054304c64
-- title:
--   Glue Rep
-- statement:
--   Definitions and structural lemmas for Glue Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DeterminantRepresentations/GlueRep.lean

import Definitions.hex_76.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_RepAlg
import Definitions.hex_75.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_Imports
import Definitions.hex_6d.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepCont
import Definitions.hex_a4.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepApi
import Definitions.hex_2c.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_MapApi
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
open Polynomial UpperTheory.V.W
def UpperTheory.V.AlgebraTools.Det.piRep {n : ℕ} {G X : Type} [Group G] (K : X → Type) [∀ x, CommRing (K x)]
    (ρ : ∀ x, G →* Matrix (Fin n) (Fin n) (K x)) : G →* Matrix (Fin n) (Fin n) (∀ x, K x) where
  toFun g := Matrix.of fun i j x => ρ x g i j
  map_one' := by
    ext i j x
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' g h := by
    ext i j x
    simp [Matrix.mul_apply, Finset.sum_apply]


