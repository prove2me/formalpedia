-- Prove2me | Definitions.hex_22.hex_40.Def_P06_OddCycleCertificateModel
-- name    : P06_OddCycleCertificateModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T09:31:21.528273+00:00
-- url     : https://prove2.me/theorems/2240b35c-f07b-51c1-b7b9-14e267fa37cb
-- title:
--   Explicit source-slot polynomial for odd two-color obstruction
-- statement:
--   Over F₂, independently represent the two vertex colors and coverage and edge constraint slots, together with their zero-slot and native substitutions. The source polynomial is a sum of constant-shape local terms indexed by the vertices.
-- source:
--   P06 research archive, Mycielski coloring contradiction certificate: verified odd-cycle base only; no originality claim.

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Mycielski
noncomputable section

def oddRowLift {R : Type} [CommRing R] {n : ℕ} (e : Equiv.Perm (Fin n))
    (x y A Ex Ey : Fin n → R) (i : Fin n) : R :=
  A i + x i * y i * A (e i) + y i * Ex i + x i * Ey i +
    y i * y (e i) * Ex i

def oddEdgeLift {R : Type} [CommRing R] {n : ℕ} (e : Equiv.Perm (Fin n))
    (x y Ex Ey Row : Fin n → R) (i : Fin n) : R :=
  Ex i + Ey i + Row i * y (e i) + (1 + x i) * Row (e i)

inductive SlotVar (n : ℕ)
  | x : Fin n → SlotVar n
  | y : Fin n → SlotVar n
  | coverage : Fin n → SlotVar n
  | edgeX : Fin n → SlotVar n
  | edgeY : Fin n → SlotVar n
  deriving DecidableEq

abbrev CyclePoly (n : ℕ) := MvPolynomial (SlotVar n) (ZMod 2)

noncomputable def polyVertexX {n : ℕ} : Fin n → CyclePoly n := fun i => MvPolynomial.X (.x i)
noncomputable def polyVertexY {n : ℕ} : Fin n → CyclePoly n := fun i => MvPolynomial.X (.y i)

def polyCoverageSlot {n : ℕ} (i : Fin n) : CyclePoly n :=
  MvPolynomial.X (.coverage i)
def polyEdgeXSlot {n : ℕ} (i : Fin n) : CyclePoly n :=
  MvPolynomial.X (.edgeX i)
def polyEdgeYSlot {n : ℕ} (i : Fin n) : CyclePoly n :=
  MvPolynomial.X (.edgeY i)

def sourceCertificate {n : ℕ} (e : Equiv.Perm (Fin n)) : CyclePoly n :=
  ∑ i : Fin n, oddEdgeLift e polyVertexX polyVertexY
    polyEdgeXSlot polyEdgeYSlot
    (oddRowLift e polyVertexX polyVertexY
      polyCoverageSlot polyEdgeXSlot polyEdgeYSlot) i
def zeroSourceValuation {n : ℕ} : SlotVar n → CyclePoly n
  | .x i => polyVertexX i
  | .y i => polyVertexY i
  | .coverage _ => 0
  | .edgeX _ => 0
  | .edgeY _ => 0

def nativeSourceValuation {n : ℕ} (e : Equiv.Perm (Fin n)) :
    SlotVar n → CyclePoly n
  | .x i => polyVertexX i
  | .y i => polyVertexY i
  | .coverage i => (1 + polyVertexX i) * (1 + polyVertexY i)
  | .edgeX i => polyVertexX i * polyVertexX (e i)
  | .edgeY i => polyVertexY i * polyVertexY (e i)



end
end Mycielski


