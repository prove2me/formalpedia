-- Prove2me | Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:27:30.701495+00:00
-- url     : https://prove2.me/theorems/20aef332-e907-43c5-bbb9-a05e00cfdfee
-- title:
--   Curve Base
-- statement:
--   Definitions and structural lemmas for Curve Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveBase.lean

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory AlgebraicGeometry Order Topology
universe u
namespace GroundTheory.Arith.SchemeCoh
section Scalars
variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
noncomputable def scalarRingHom : k →+* Γ(X, ⊤) :=
  @algebraMap k Γ(X, ⊤) _ _ (overAlgebra (.of k))
noncomputable instance stalkAlgebra (x : X) : Algebra k (X.presheaf.stalk x) :=
  ((X.presheaf.germ ⊤ x trivial).hom.comp (scalarRingHom X)).toAlgebra
lemma algebraMap_stalk (x : X) (c : k) :
    algebraMap k (X.presheaf.stalk x) c = X.presheaf.germ ⊤ x trivial (scalarRingHom X c) := rfl
variable [IsIntegral X]
instance : Nonempty (⊤ : X.Opens) := ⟨⟨(inferInstance : Nonempty X).some, trivial⟩⟩
noncomputable instance functionFieldAlgebra : Algebra k X.functionField :=
  ((X.germToFunctionField ⊤).hom.comp (scalarRingHom X)).toAlgebra
lemma algebraMap_functionField (c : k) :
    algebraMap k X.functionField c = X.germToFunctionField ⊤ (scalarRingHom X c) := rfl
instance (x : X) : IsScalarTower k (X.presheaf.stalk x) X.functionField := by
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  rw [algebraMap_functionField, algebraMap_stalk,
    ← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (show x ∈ (⊤ : X.Opens) from trivial)]
end Scalars
section DimensionOne
variable {X : Scheme.{u}}
lemma coheight_le_topologicalKrullDim (x : X) :
    (coheight x : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  let := specializationOrder X
  have h := coheight_le_krullDim
    (irreducibleSetEquivPoints.symm x : TopologicalSpace.IrreducibleCloseds X)
  rw [coheight_orderIso] at h
  exact h
lemma coheight_le_one (hX : topologicalKrullDim X ≤ 1) (x : X) : coheight x ≤ 1 := by
  have := (coheight_le_topologicalKrullDim x).trans hX
  exact_mod_cast this
variable [IsIntegral X]
lemma coheight_eq_one (hX : topologicalKrullDim X ≤ 1) {x : X} (hx : x ≠ genericPoint X) :
    coheight x = 1 := by
  refine le_antisymm (coheight_le_one hX x) ?_
  rw [Order.one_le_iff_ne_zero, Ne, coheight_eq_zero]
  intro hmax
  have h1 : x ≤ genericPoint X := genericPoint_specializes x
  have h2 : genericPoint X ≤ x := hmax h1
  exact hx (Specializes.antisymm (h2 : x ⤳ genericPoint X) (h1 : genericPoint X ⤳ x)).eq
lemma ringKrullDim_stalk_eq_one (hX : topologicalKrullDim X ≤ 1) {x : X}
    (hx : x ≠ genericPoint X) : ringKrullDim (X.presheaf.stalk x) = 1 := by
  rw [ringKrullDim_stalk_eq_coheight, coheight_eq_one hX hx]
  rfl
lemma PrimeDivisor.point_ne_genericPoint (Z : PrimeDivisor X) : Z.point ≠ genericPoint X := by
  intro h
  have h1 := Z.coheight_point
  rw [h, coheight_eq_zero.mpr (fun y _ => genericPoint_specializes y)] at h1
  exact zero_ne_one h1
noncomputable def primeDivisorEquiv (hX : topologicalKrullDim X ≤ 1) :
    PrimeDivisor X ≃ {x : X // x ≠ genericPoint X} where
  toFun Z := ⟨Z.point, Z.point_ne_genericPoint⟩
  invFun x := ⟨x.1, ringKrullDim_stalk_eq_one hX x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end DimensionOne
end GroundTheory.Arith.SchemeCoh


