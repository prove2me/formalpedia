-- Prove2me | Definitions.hex_da.hex_ab.Def_P07BridgeData
-- name    : P07BridgeData
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T02:20:52.131499+00:00
-- url     : https://prove2.me/theorems/daabef72-6f24-5168-b9bd-7ab7f7a39c2d
-- title:
--   Coordinates connecting quartic bidegree blocks to coefficient grids
-- statement:
--   Complementary pairs in each four-variable lane, indexing the quartic coefficient grid and the middle multiplication block. Imports the P07 block and grid models.
-- source:
--   P07 model research record, 2026-12-05; reconstructed coordinate bridge.

module
public import Definitions.hex_46.hex_1c.Def_P07BlockCore
public import Definitions.hex_87.hex_3e.Def_P07PureResult
public import Mathlib.Tactic.FinCases
public import Lean.Elab.Tactic.Omega
@[expose] public section

namespace P07CoefficientBridge
open P07BlockBridge

def leftPair : Fin 6 → Support := ![{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}]
def rightPair : Fin 6 → Support := ![{4,5}, {4,6}, {4,7}, {5,6}, {5,7}, {6,7}]
def allLeft : Support := {0,1,2,3}
def allRight : Support := {4,5,6,7}
def codedQuartic (i j : Fin 6) : Support :=
  (allLeft \ leftPair i) ∪ (allRight \ rightPair j)
end P07CoefficientBridge

namespace P07SideXBridge
open P07BlockBridge

def leftOne : Fin 4 → Support := ![{0}, {1}, {2}, {3}]
def pairIx (i j : Fin 4) (hne : i ≠ j) : Fin 6 :=
  ⟨PlaneProof.pairCode i.val j.val, by
    fin_cases i <;> fin_cases j <;> simp_all [PlaneProof.pairCode]⟩
end P07SideXBridge

namespace P07SideYBridge
open P07BlockBridge

def rightOne : Fin 4 → Support := ![{4}, {5}, {6}, {7}]
end P07SideYBridge


