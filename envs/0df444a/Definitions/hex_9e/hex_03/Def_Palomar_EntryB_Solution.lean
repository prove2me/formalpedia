-- Prove2me | Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
-- name    : Palomar_EntryB_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T08:03:02.568319+00:00
-- url     : https://prove2.me/theorems/9e031db9-2314-5863-877c-f7f935143942
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Aakash Gurung (GrgAakash/tunnell-two-to-one-map; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Two-to-one executable map between Tunnell representation sets development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Theorems.hex_27.hex_bf.Thm_TunnellMap_directTargetUsed_iff

set_option autoImplicit true
namespace TunnellN41
open TunnellMap TunnellMap.Examples41
def BRep (n : ℤ) : Type :=
  {p : ℤ × ℤ × ℤ // 2 * p.1 ^ 2 + p.2.1 ^ 2 + 8 * p.2.2 ^ 2 = n}
def ARep (n : ℤ) : Type :=
  {p : ℤ × ℤ × ℤ // 2 * p.1 ^ 2 + p.2.1 ^ 2 + 32 * p.2.2 ^ 2 = n}
def DirectTargetUsed {n : ℤ} (p : ARep n) : Prop :=
  (∃ q : ℤ, Odd q ∧ p.1.1 + 4 * p.1.2.2 - p.1.2.1 = 4 * q) ∨
    (∃ q : ℤ, Odd q ∧ p.1.1 - 4 * p.1.2.2 + p.1.2.1 = 4 * q) ∨
    (∃ q : ℤ, Odd q ∧ p.1.1 = 2 * q)
def AResidual (n : ℤ) : Type := {p : ARep n // ¬ DirectTargetUsed p}
def bEquiv (n : ℤ) : BRep n ≃ TunnellMap.BRep n where
  toFun p := ⟨⟨p.1.1, p.1.2.1, p.1.2.2⟩, p.2⟩
  invFun q := ⟨(q.1.x, q.1.y, q.1.z), q.2⟩
  left_inv := by rintro ⟨⟨a, b, c⟩, h⟩; rfl
  right_inv := by rintro ⟨⟨a, b, c⟩, h⟩; rfl
def aEquiv (n : ℤ) : ARep n ≃ TunnellMap.ARep n where
  toFun p := ⟨⟨p.1.1, p.1.2.1, p.1.2.2⟩, p.2⟩
  invFun q := ⟨(q.1.x, q.1.y, q.1.z), q.2⟩
  left_inv := by rintro ⟨⟨a, b, c⟩, h⟩; rfl
  right_inv := by rintro ⟨⟨a, b, c⟩, h⟩; rfl
theorem directTargetUsed_iff {n : ℤ} (p : ARep n) :
    DirectTargetUsed p ↔ TunnellMap.DirectTargetUsed (aEquiv n p) :=
  Iff.rfl
def arEquiv (n : ℤ) : AResidual n ≃ TunnellMap.AResidual n :=
  (aEquiv n).subtypeEquiv fun p => not_congr (directTargetUsed_iff p)
def tunnellMap41 : BRep 41 → ARep 41 := fun p =>
  (aEquiv 41).symm
    (TunnellMap.Examples41.tunnellMapTotal41 (bEquiv 41 p))
def source1 : BRep 41 := ⟨(-2, -5, -1), by norm_num⟩
def source2 : BRep 41 := ⟨(-2, -5, 1), by norm_num⟩
def source3 : BRep 41 := ⟨(-2, 5, -1), by norm_num⟩
def source4 : BRep 41 := ⟨(-2, 5, 1), by norm_num⟩
def targetDirect : ARep 41 := ⟨(2, -1, 1), by norm_num⟩
def sourceDirectEven : BRep 41 := ⟨(2, -1, 2), by norm_num⟩
def sourceDirectOdd : BRep 41 := ⟨(-4, -1, 1), by norm_num⟩
def targetResidual : ARep 41 := ⟨(4, -3, 0), by norm_num⟩
def sourceResidualEven : BRep 41 := ⟨(4, -3, 0), by norm_num⟩
def sourceResidualOdd : BRep 41 := ⟨(-2, -5, 1), by norm_num⟩
structure DAEvent where
  /-- The canonical lifted representative of the proposing source orbit. -/
  proposer : ℤ × ℤ × ℤ
  /-- The canonical lifted representative of the proposed target orbit. -/
  target : ℤ × ℤ × ℤ
  /-- The projective key `(Q(d), d₁, d₂, d₃)` of the proposed edge. -/
  key : ℤ × ℤ × ℤ × ℤ
  /-- The sign `η ∈ {±1}` of the proposed edge. -/
  sign : ℤ
  /-- Whether the outcome was acceptance by a previously free target. -/
  accepted : Bool
def prodOf (t : TunnellMap.Triple) : ℤ × ℤ × ℤ := (t.x, t.y, t.z)
def eventOf (e : TunnellMap.RecordDA.DAEvent 41) : DAEvent where
  proposer := prodOf (TunnellMap.residualSourceLift e.proposer)
  target := prodOf e.target
  key := (e.key.form, e.key.x, e.key.y, e.key.z)
  sign := e.sign
  accepted := decide (e.outcome = TunnellMap.RecordDA.DAOutcome.accept)
def daTrace41 : List DAEvent := TunnellMap.Examples41.daEvents41.map eventOf
def unliftSource (E : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (E.1, E.2.1, E.2.2 / 2)
def unliftTarget (F : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (F.1, F.2.1, F.2.2 / 4)
def scaleTriple (s : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (s * v.1, s * v.2.1, s * v.2.2)
end TunnellN41


