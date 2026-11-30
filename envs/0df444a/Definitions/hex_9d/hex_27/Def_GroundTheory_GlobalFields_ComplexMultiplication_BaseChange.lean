-- Prove2me | Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T12:01:21.516893+00:00
-- url     : https://prove2.me/theorems/9d27f358-175c-5780-832b-af06f595b0ed
-- title:
--   Base Change
-- statement:
--   Definitions and structural lemmas for Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChange.lean

import Mathlib
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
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
section FF
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F') (E : WeierstrassCurve F)
noncomputable def ffMap : E.toAffine.FunctionField →+* (E.map σ).toAffine.FunctionField :=
  letI := σ.toAlgebra
  (bcEmb (F' := F') E).toRingHom
noncomputable def ffCongr {C D : WeierstrassCurve F'} (h : C = D) :
    C.toAffine.FunctionField ≃+* D.toAffine.FunctionField := by
  subst h; exact RingEquiv.refl _
end FF
section Map
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F')
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
noncomputable def _root_.GroundTheory.Arith.Abelian.Isogeny.map (φ : Isogeny E E') : Isogeny (E.map σ) (E'.map σ) :=
  letI := σ.toAlgebra
  letI := Classical.decEq F'
  isogBaseChange (F' := F') φ
end Map
section Congr
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F')
variable {C D C' D' C'' D'' : WeierstrassCurve F'} [C.IsElliptic] [D.IsElliptic] [C'.IsElliptic]
  [D'.IsElliptic] [C''.IsElliptic] [D''.IsElliptic]
noncomputable def _root_.GroundTheory.Arith.Abelian.Isogeny.congr (hC : C = D) (hC' : C' = D')
    (φ : Isogeny C C') : Isogeny D D' := by
  subst hC hC'; exact φ
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
noncomputable def _root_.GroundTheory.Arith.Abelian.Isogeny.mapOf (hE : E.map σ = D) (hE' : E'.map σ = D')
    (φ : Isogeny E E') : Isogeny D D' :=
  (φ.map σ).congr hE hE'
end Congr
end GroundTheory.Global


