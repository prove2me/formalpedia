-- Prove2me | Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroDeformationFactorsThroughLinear
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroDeformationFactorsThroughLinear
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:35:12.161347+00:00
-- url     : https://prove2.me/theorems/165c02af-ed12-47e5-8d06-559a0304c7ac
-- title:
--   Square Zero Deformation Factors Through Linear
-- statement:
--   Definitions and structural lemmas for Square Zero Deformation Factors Through Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareZeroDeformationFactorsThroughLinear.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory
namespace FirstOrderPoints
open TrivSqZeroExt
variable {R₀ B K : Type} [CommRing R₀] [CommRing B] [Field K] [Algebra R₀ B]
  [Algebra B K] [Algebra R₀ K] [IsScalarTower R₀ B K]
def derOf (h : B →+* DualNumber K) (hfst : ∀ b, (h b).fst = algebraMap B K b)
    (hc : ∀ a : R₀, (h (algebraMap R₀ B a)).snd = 0) : Derivation R₀ B K :=
  Derivation.mk'
    { toFun := fun b => (h b).snd
      map_add' := fun x y => by simp
      map_smul' := fun a b => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, map_mul, snd_mul, hc, hfst, smul_zero, add_zero, smul_eq_mul,
          ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def] }
    (fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul, hfst, Algebra.smul_def,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, Algebra.algebraMap_self,
        RingHom.id_apply]
      ring)
end FirstOrderPoints
end GlobalTheory
namespace GlobalTheory
namespace FirstOrderPoints
open TrivSqZeroExt
end FirstOrderPoints
end GlobalTheory


