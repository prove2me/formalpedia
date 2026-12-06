-- Prove2me | Definitions.hex_ee.hex_7b.Def_PvsNP_NativeVirtualTape
-- name    : PvsNP_NativeVirtualTape
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-06T06:23:27.779971+00:00
-- url     : https://prove2.me/theorems/ee7b7030-0ac0-5017-b110-99cf3d64c63f
-- title:
--   Locally updated auxiliary stores for ranked native certificates
-- statement:
--   An address-indexed Boolean store has a fixed initialization and update using the native scan and a bounded tuple of previous auxiliary values. A certificate relation may inspect both actual tape cells and auxiliary cells.
-- source:
--   Finite-coordinate native relation certificates, https://prove2.me/definitions/00b69e85-a864-50e3-8876-8ebd53d69315 .

import Definitions.hex_00.hex_b6.Def_PvsNP_NativeRelationalSummary

set_option autoImplicit false

namespace PvsNP.NativeVirtualTape

open Turing.MultiTapeTM.Universal PvsNP.WorkTapeAlphabet PvsNP.NativeRelationalSummary
open PvsNP.NativeCellSummary (Control)

structure Relation (d : Desc) (virtual : Type*) (realArity virtualArity : ℕ) where
  realAddresses : Fin realArity → Address d
  virtualAddresses : Fin virtualArity → virtual
  valid : (Fin realArity → Symbol) → (Fin virtualArity → Bool) → Prop

/-- An auxiliary store is determined by a prescribed initial value and an
address-local update. It contributes no symbols to the native read tuple. -/
structure Scheme (d : Desc) (State Query Virtual : Type*)
    (realArity virtualArity guardArity updateArity : ℕ) where
  initialState : State
  initialValue : Virtual → Bool
  relation : State → Query → Relation d Virtual realArity virtualArity
  invariant : Control d → State → Prop
  rank : Control d → State → ℕ
  advance : Control d → State → List Symbol → State
  guardReads : Control d → State → Fin guardArity → Virtual
  guard : Control d → State → List Symbol → (Fin guardArity → Bool) → Prop
  guardSupport : Control d → State → List Query
  transferSupport : Control d → State → List Symbol → Query → List Query
  dependencies : Control d → State → List Symbol → Virtual → Fin updateArity → Virtual
  updateValue : Control d → State → List Symbol → Virtual → (Fin updateArity → Bool) → Bool

variable {d : Desc} {State Query Virtual : Type*}
variable {realArity virtualArity guardArity updateArity : ℕ}

def Scheme.advanceVirtual (scheme : Scheme d State Query Virtual
    realArity virtualArity guardArity updateArity)
    (c : Control d) (s : State) (reads : List Symbol) (aux : Virtual → Bool) : Virtual → Bool :=
  fun p => scheme.updateValue c s reads p (fun j => aux (scheme.dependencies c s reads p j))

def Scheme.lift (scheme : Scheme d State Query Virtual realArity virtualArity guardArity updateArity) :
    Plan d realArity (State × (Virtual → Bool)) Query where
  start := (scheme.initialState, scheme.initialValue)
  clause state q :=
    let relation := scheme.relation state.1 q
    ⟨relation.realAddresses, fun values =>
      relation.valid values (fun j => state.2 (relation.virtualAddresses j))⟩
  advance c state reads :=
    (scheme.advance c state.1 reads, scheme.advanceVirtual c state.1 reads state.2)
  invariant c state := scheme.invariant c state.1
  rank c state := scheme.rank c state.1
  readGuard c state reads := scheme.guard c state.1 reads (fun j => state.2 (scheme.guardReads c state.1 j))
  readSupport c state := scheme.guardSupport c state.1
  transferSupport c state reads := scheme.transferSupport c state.1 reads


end PvsNP.NativeVirtualTape


