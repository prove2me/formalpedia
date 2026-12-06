-- Prove2me | Definitions.hex_b2.hex_e8.Def_PvsNP_NativeCellSummary
-- name    : PvsNP_NativeCellSummary
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-06T06:00:41.427717+00:00
-- url     : https://prove2.me/theorems/b2e80961-b6a7-5059-9bd3-5c1e1d6697b0
-- title:
--   Address-indexed partial facts about native work tapes
-- statement:
--   Record the native control state, input position, and signed work-head positions, and represent known symbols by a function from tape addresses to optional facts. An address can be unknown, known blank, or known nonblank. One native step preserves old facts away from the old heads. At an old head it supplies the recorded write when present and the current read otherwise.
-- source:
--   Native ranked moving footprints, https://prove2.me/definitions/82275557-09c0-5f9a-847a-0a786c4cbd3a .

import Definitions.hex_82.hex_27.Def_PvsNP_NativeMovingFootprint

set_option autoImplicit false

namespace PvsNP.NativeCellSummary

open Turing.MultiTapeTM.Universal
open PvsNP.DescStackMicrosteps PvsNP.AddressTapeReplay
open PvsNP.AddressTraceCriterion (displacement)

structure Control (d : Desc) where
  state : Option ℕ
  input : ℕ
  head : Fin d.tapes → ℤ

/-- An absent fact differs from a known blank. Facts may be represented by a
procedure on addresses, with no bound on the number of addresses they describe. -/
abbrev Knowledge (d : Desc) := Fin d.tapes → ℤ → Option (Option ℕ)

def project (d : Desc) (c : SCfg) : Control d :=
  ⟨c.state, c.inputPos, fun k => (tapeAt c.workTapes k.val).head⟩

def advanceControl {d : Desc} (x : List ℕ) (c : Control d) (a : Act) : Control d :=
  ⟨a.state, moveInput c.input (inputSymbol x c.input) a.inputTape,
    fun k => c.head k + displacement (actAt a.workTapes k.val).2⟩

def consistent {d : Desc} (c : Control d) (facts : Knowledge d) (reads : List (Option ℕ)) : Prop :=
  ∀ k v, facts k (c.head k) = some v → reads[k.val]? = some v

/-- At the old head, use the exact write if present and the actual read
otherwise. Away from the old head, only an earlier fact can be retained. -/
def available {d : Desc} (c : Control d) (facts : Knowledge d) (reads : List (Option ℕ))
    (a : Act) : Knowledge d := fun k p =>
  if p = c.head k then (actAt a.workTapes k.val).1.orElse (fun _ => reads[k.val]?) else facts k p

def entails {d : Desc} (source target : Knowledge d) : Prop :=
  ∀ k p v, target k p = some v → source k p = some v

def honest {d : Desc} (c : SCfg) (facts : Knowledge d) : Prop :=
  ∀ k p v, facts k p = some v → cell (tapeAt c.workTapes k.val) p = v
end PvsNP.NativeCellSummary


