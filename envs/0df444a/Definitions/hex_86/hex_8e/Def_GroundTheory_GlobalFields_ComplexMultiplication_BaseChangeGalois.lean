-- Prove2me | Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:36:10.67837+00:00
-- url     : https://prove2.me/theorems/868ee3a8-d9bc-5989-b203-60e7742bdc35
-- title:
--   Base Change Galois
-- statement:
--   Definitions and structural lemmas for Base Change Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeGalois.lean

import Mathlib
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
section Conj
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
variable (E) in

theorem baseChange_map_algEquiv (g : Ω ≃ₐ[F] Ω) :
    (E.baseChange Ω).map (g : Ω →+* Ω) = E.baseChange Ω :=
  WeierstrassCurve.map_baseChange (R := F) (S := F) E (g : Ω →ₐ[F] Ω)
noncomputable def _root_.GroundTheory.Arith.Abelian.Isogeny.conj (g : Ω ≃ₐ[F] Ω)
    (ψ : Isogeny (E.baseChange Ω) (E'.baseChange Ω)) :
    Isogeny (E.baseChange Ω) (E'.baseChange Ω) :=
  ψ.mapOf (g : Ω →+* Ω) (baseChange_map_algEquiv E g) (baseChange_map_algEquiv E' g)
variable (E E') in

theorem map_galFF_curve' (g : Ω ≃ₐ[F] Ω) :
    ((E'.baseChange Ω).baseChange (E.baseChange Ω).toAffine.FunctionField).map
      (galFF E g : _ →+* _) =
      (E'.baseChange Ω).baseChange (E.baseChange Ω).toAffine.FunctionField := by
  have e : ∀ a : F, galFF E g (algebraMap Ω (E.baseChange Ω).toAffine.FunctionField
      (algebraMap F Ω a)) = algebraMap Ω _ (algebraMap F Ω a) := fun a => by
    rw [galFF_algebraMap, AlgEquiv.commutes]
  ext <;> exact e _
variable (E E') in

noncomputable def galPt (g : Ω ≃ₐ[F] Ω) :
    ((E'.baseChange Ω).baseChange (E.baseChange Ω).toAffine.FunctionField).toAffine.Point →+
      ((E'.baseChange Ω).baseChange (E.baseChange Ω).toAffine.FunctionField).toAffine.Point :=
  autPoint _ (galFF E g) (map_galFF_curve' E E' g)
end Conj
section Torsion
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [DecidableEq Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
end Torsion
end GroundTheory.Global


