-- Prove2me | Definitions.hex_f6.hex_3b.Def_B66P0609
-- name    : B66P0609
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:21:02.210935+00:00
-- url     : https://prove2.me/theorems/f63b4c74-4b35-5d89-a501-9dd2d3786b9a
-- title:
--   Shared feasibility for two binary affine modules
-- statement:
--   The shared vector is extendable if its private contribution can complete the corresponding affine equation. The joint map retains separate private inputs.
-- source:
--   Formalized research result, inventory entry P06-09.

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace BinaryInterfaceSeparation

abbrev K := ZMod 2

/-- Constraints A x + B u = a with shared x and private u. -/
def allows {X U Y : Type} [AddCommGroup X] [AddCommGroup U] [AddCommGroup Y]
    [Module K X] [Module K U] [Module K Y] (A : X →ₗ[K] Y) (B : U →ₗ[K] Y) (a : Y) (x : X) : Prop :=
  ∃ u, A x + B u = a

/-- The joint *homogeneous* map has one shared vector and independent private vectors. -/
def joint {X U V Y Z : Type} [AddCommGroup X] [AddCommGroup U] [AddCommGroup V] [AddCommGroup Y] [AddCommGroup Z]
    [Module K X] [Module K U] [Module K V] [Module K Y] [Module K Z]
    (A : X →ₗ[K] Y) (B : U →ₗ[K] Y) (C : X →ₗ[K] Z) (D : V →ₗ[K] Z) : (X × U × V) →ₗ[K] (Y × Z) where
  toFun x := (A x.1 + B x.2.1, C x.1 + D x.2.2)
  map_add' x y := by ext <;> simp [add_add_add_comm]
  map_smul' t x := by ext <;> simp [smul_add]

end BinaryInterfaceSeparation


