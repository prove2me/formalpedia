-- Prove2me | Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
-- name    : CompositionAlgebras_Octonions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:00:10.945569+00:00
-- url     : https://prove2.me/theorems/4e780a7e-5c85-5c69-8b1e-ca9af43da495
-- title:
--   Octonions
-- statement:
--   Definitions and structural lemmas for Octonions, from Bryan Ehrlich (ehrlich-b/composition-algebras; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Euclidean composition algebras over the reals: Hurwitz's theorem, octonions, and Cayley-Dickson doubling development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
structure Octonion where
  /-- The 8 real components. -/
  coords : Fin 8 → ℝ
namespace Octonion
instance : Zero Octonion := ⟨⟨fun _ => 0⟩⟩
instance : Add Octonion := ⟨fun a b => ⟨fun i => a.coords i + b.coords i⟩⟩
instance : Neg Octonion := ⟨fun a => ⟨fun i => -(a.coords i)⟩⟩
instance : SMul ℝ Octonion := ⟨fun r a => ⟨fun i => r * a.coords i⟩⟩
def one : Octonion := ⟨fun i => if i = 0 then 1 else 0⟩
def basisVec (i : Fin 8) : Octonion := ⟨fun j => if j = i then 1 else 0⟩
def mul (a b : Octonion) : Octonion where
  coords k :=
    if k.val = 0 then a.coords 0 * b.coords 0 - a.coords 1 * b.coords 1 - a.coords 2 * b.coords 2 - a.coords 3 * b.coords 3 - a.coords 4 * b.coords 4 - a.coords 5 * b.coords 5 - a.coords 6 * b.coords 6 - a.coords 7 * b.coords 7
    else if k.val = 1 then a.coords 0 * b.coords 1 + a.coords 1 * b.coords 0 + a.coords 2 * b.coords 4 - a.coords 4 * b.coords 2 + a.coords 3 * b.coords 7 - a.coords 7 * b.coords 3 + a.coords 5 * b.coords 6 - a.coords 6 * b.coords 5
    else if k.val = 2 then a.coords 0 * b.coords 2 + a.coords 2 * b.coords 0 + a.coords 4 * b.coords 1 - a.coords 1 * b.coords 4 + a.coords 3 * b.coords 5 - a.coords 5 * b.coords 3 + a.coords 6 * b.coords 7 - a.coords 7 * b.coords 6
    else if k.val = 3 then a.coords 0 * b.coords 3 + a.coords 3 * b.coords 0 + a.coords 5 * b.coords 2 - a.coords 2 * b.coords 5 + a.coords 4 * b.coords 6 - a.coords 6 * b.coords 4 + a.coords 7 * b.coords 1 - a.coords 1 * b.coords 7
    else if k.val = 4 then a.coords 0 * b.coords 4 + a.coords 4 * b.coords 0 + a.coords 1 * b.coords 2 - a.coords 2 * b.coords 1 + a.coords 6 * b.coords 3 - a.coords 3 * b.coords 6 + a.coords 5 * b.coords 7 - a.coords 7 * b.coords 5
    else if k.val = 5 then a.coords 0 * b.coords 5 + a.coords 5 * b.coords 0 + a.coords 2 * b.coords 3 - a.coords 3 * b.coords 2 + a.coords 7 * b.coords 4 - a.coords 4 * b.coords 7 + a.coords 6 * b.coords 1 - a.coords 1 * b.coords 6
    else if k.val = 6 then a.coords 0 * b.coords 6 + a.coords 6 * b.coords 0 + a.coords 3 * b.coords 4 - a.coords 4 * b.coords 3 + a.coords 1 * b.coords 5 - a.coords 5 * b.coords 1 + a.coords 7 * b.coords 2 - a.coords 2 * b.coords 7
    else a.coords 0 * b.coords 7 + a.coords 7 * b.coords 0 + a.coords 4 * b.coords 5 - a.coords 5 * b.coords 4 + a.coords 2 * b.coords 6 - a.coords 6 * b.coords 2 + a.coords 1 * b.coords 3 - a.coords 3 * b.coords 1
instance : Mul Octonion where mul := mul
def conj (a : Octonion) : Octonion :=
  ⟨fun i => if i = 0 then a.coords 0 else -(a.coords i)⟩
def re (a : Octonion) : ℝ := a.coords 0
def norm_sq (a : Octonion) : ℝ := Finset.univ.sum fun i => (a.coords i) ^ 2
def imagUnit (i : Fin 7) : Octonion := basisVec ⟨i.val + 1, by omega⟩
def IsUnitImag (u : Octonion) : Prop :=
  re u = 0 ∧ norm_sq u = 1
structure ComplexStructure where
  u : Octonion
  is_unit_imag : IsUnitImag u
def complexSubspace (J : ComplexStructure) : Set Octonion :=
  { a | ∃ (r s : ℝ), a = r • one + s • J.u }
end Octonion


