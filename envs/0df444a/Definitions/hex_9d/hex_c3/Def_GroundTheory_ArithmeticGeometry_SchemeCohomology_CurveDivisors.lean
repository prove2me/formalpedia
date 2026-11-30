-- Prove2me | Definitions.hex_9d.hex_c3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveDivisors
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveDivisors
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T22:40:36.248034+00:00
-- url     : https://prove2.me/theorems/9dc39c03-8836-49d8-97d9-f10af7b0c5f6
-- title:
--   Curve Divisors
-- statement:
--   Definitions and structural lemmas for Curve Divisors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveDivisors.lean

import Mathlib
import Definitions.hex_f5.hex_f3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurvePlaces
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Theorems.hex_fa.hex_38.Thm_GroundTheory_FunctionField_Place_valuation_le_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory AlgebraicGeometry Order Topology Module
open scoped WithZero
universe u
namespace GroundTheory.Arith.SchemeCoh
open GroundTheory.FunctionField
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormalScheme X]
namespace PrimeDivisor
omit [IsLocallyNoetherian X] [IsNormalScheme X] in
lemma algebraMap_stalk_injective (x : X) :
    Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _
noncomputable def stalkAlgEquiv (Z : PrimeDivisor X) :
    X.presheaf.stalk Z.point ≃ₐ[k] (Z.toPlace (k := k)).ring :=
  AlgEquiv.ofBijective
    { toRingHom := (Z.stalkToPlaceRing (k := k)).hom
      commutes' := fun c => by
        apply Subtype.val_injective
        change algebraMap (X.presheaf.stalk Z.point) X.functionField
          (algebraMap k (X.presheaf.stalk Z.point) c) = algebraMap k X.functionField c
        rw [← IsScalarTower.algebraMap_apply] }
    ⟨fun a b h => algebraMap_stalk_injective Z.point (congrArg Subtype.val h), fun r => by
      obtain ⟨a, ha⟩ := (Z.valuation_le_one_iff r).mp ((Z.mem_toPlace_ring r).mp r.2)
      exact ⟨a, Subtype.val_injective ha⟩⟩
noncomputable def degree (Z : PrimeDivisor X) : ℕ :=
  finrank k (IsLocalRing.ResidueField (X.presheaf.stalk Z.point))
end PrimeDivisor
noncomputable def WeilDivisor.degree : WeilDivisor X →+ ℤ :=
  Finsupp.liftAddHom fun Z => AddMonoidHom.mulRight ((Z.degree (k := k) : ℕ) : ℤ)
variable [IsProper (X ↘ Spec (.of k))]
noncomputable def divisorEquiv (hX : topologicalKrullDim X ≤ 1) :
    WeilDivisor X ≃+ Divisor k X.functionField :=
  Finsupp.domCongr (placeEquiv hX)
variable [IsFunctionField k X.functionField]
end GroundTheory.Arith.SchemeCoh


