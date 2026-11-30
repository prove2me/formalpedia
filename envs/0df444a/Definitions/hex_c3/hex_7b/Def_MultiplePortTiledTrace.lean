-- Prove2me | Definitions.hex_c3.hex_7b.Def_MultiplePortTiledTrace
-- name    : MultiplePortTiledTrace
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-11-27T19:09:41.875678+00:00
-- url     : https://prove2.me/theorems/c37b5138-ec07-5b62-84bd-d57e9e775786
-- title:
--   Local work-tape traces with multiple sequential read ports
-- statement:
--   A machine has one local work tape with an integer head position and several separate sequential read ports. A boundary stamp records the control, the work head, and the next offset of every port. A segment records its port reads while the head starts each transition in a specified region.
-- source:
--   Sequential probe stream and append-only output monitor in the work-movement lower bound for exact low-degree table completion.

import Definitions.hex_ee.hex_58.Def_SingleTapeWorkBoundary

set_option autoImplicit false

namespace PvsNP.PortStreamReplay

open WorkBoundarySplice

variable {Port Read Q Γ : Type} [DecidableEq Port]

abbrev Word (Port Read : Type) := Port → ℕ → Read

inductive Command (Port Read Q Γ : Type)
  | localStep (state : Q) (value : Γ) (motion : Motion)
  | read (port : Port) (next : Read → Q)
  | halt

abbrev Program (Port Read Q Γ : Type) := Q → Γ → Command Port Read Q Γ

structure Cursor (Port Q Γ : Type) where
  work : Config Q Γ
  next : Port → ℕ

def tick (M : Program Port Read Q Γ) (word : Word Port Read) (a : Cursor Port Q Γ) :
    Option (Cursor Port Q Γ × Option (Port × ℕ)) :=
  match M a.work.state (a.work.tape a.work.head) with
  | .localStep q value d =>
      some (⟨⟨q, d.shift a.work.head, write a.work.tape a.work.head value⟩, a.next⟩, none)
  | .read p next =>
      some (⟨{a.work with state := next (word p (a.next p))},
        Function.update a.next p (a.next p + 1)⟩, some (p, a.next p))
  | .halt => none

def merge (mask : ℤ → Bool) (owner : Bool) (a outside : Cursor Port Q Γ) : Cursor Port Q Γ :=
  let tape (i : ℤ) := if mask i = owner then a.work.tape i else outside.work.tape i
  {a with work := {a.work with tape := tape}}

/-- The head is in the active tile before each transition. The last transition
may leave the tile. Events record the port and its own sequential offset. -/
inductive Segment (M : Program Port Read Q Γ) (word : Word Port Read)
    (mask : ℤ → Bool) (owner : Bool) :
    Cursor Port Q Γ → Cursor Port Q Γ → List (Port × ℕ) → Prop
  | refl (a : Cursor Port Q Γ) : Segment M word mask owner a a []
  | next {a b c : Cursor Port Q Γ} {scanned : Option (Port × ℕ)} {more : List (Port × ℕ)} :
      mask a.work.head = owner → tick M word a = some (b, scanned) →
      Segment M word mask owner b c more →
      Segment M word mask owner a c (scanned.toList ++ more)

abbrev Run (M : Program Port Read Q Γ) (word : Word Port Read) :=
  Relation.ReflTransGen (fun a b => ∃ scanned, tick M word a = some (b, scanned))

structure Stamp (Port Q : Type) where
  control : Q
  head : ℤ
  next : Port → ℕ

def Cursor.stamp (a : Cursor Port Q Γ) : Stamp Port Q :=
  ⟨a.work.state, a.work.head, a.next⟩

variable {K : Type}

def tiledCursor {n : ℕ} (tileOf : ℤ → K) (stamps : Fin (n + 1) → Stamp Port Q)
    (history : K → Fin (n + 1) → ℤ → Γ) (i : Fin (n + 1)) : Cursor Port Q Γ :=
  ⟨⟨(stamps i).control, (stamps i).head, fun p => history (tileOf p) i p⟩, (stamps i).next⟩

end PvsNP.PortStreamReplay


