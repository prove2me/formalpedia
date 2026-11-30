-- Prove2me | Definitions.hex_99.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_LocLemma
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_LocLemma
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:58:47.78357+00:00
-- url     : https://prove2.me/theorems/99c446ae-bf77-5e41-9f46-69900bf7c801
-- title:
--   Loc Lemma
-- statement:
--   Definitions and structural lemmas for Loc Lemma, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/LocLemma.lean

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
import Definitions.hex_97.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagTriangular
import Definitions.hex_a1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagMap
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_OrdExt
import Definitions.hex_b2.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TriProdZero
import Definitions.hex_28.hex_5a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TriDiag
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
def cj {R : Type} [CommRing R] {n : ℕ} (w wi : Matrix (Fin n) (Fin n) R) (h1 : w * wi = 1)
    (h2 : wi * w = 1) : Matrix (Fin n) (Fin n) R →ₐ[R] Matrix (Fin n) (Fin n) R where
  toFun X := wi * X * w
  map_one' := by rw [mul_one, h2]
  map_zero' := by simp
  map_add' x y := by rw [mul_add, add_mul]
  map_mul' x y := by
    calc wi * (x * y) * w = wi * x * (w * wi) * y * w := by rw [h1]; simp only [mul_assoc, one_mul]
      _ = _ := by simp only [mul_assoc]
  commutes' c := by rw [mul_assoc, Algebra.commutes, ← mul_assoc, h2, one_mul]


