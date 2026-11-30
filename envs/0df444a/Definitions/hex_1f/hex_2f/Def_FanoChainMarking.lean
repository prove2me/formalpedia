-- Prove2me | Definitions.hex_1f.hex_2f.Def_FanoChainMarking
-- name    : FanoChainMarking
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-29T12:21:29.693111+00:00
-- url     : https://prove2.me/theorems/1f2f8b4d-6801-530b-868a-ae5ebc7e078b
-- title:
--   Reachable port sets and marking costs for the ordered Fano block chain
-- statement:
--   Propagate a three-bit set by the existing Fano block table. The last block uses a closing column rather than projecting its two terminal ports independently. Marking costs count every marked edge including the closing edge, and a minimum requires both an attaining choice and a bound for every choice.
-- source:
--   TradeCatLabs, P06, Ordered four-regular Fano chain, section 4 (all-length minimum), research revision ebb73b45440d942cd7b502b0edee1edd3120eb4b. Local table classification: https://prove2.me/theorems/27eb9e2d-32c9-51d7-b324-89b052e6e34a.

import Definitions.hex_60.hex_21.Def_FanoBlockTransfer

namespace FanoChain

abbrev Mask := BitVec 6
abbrev Ports := BitVec 3

/-- Each of the six marked edges costs one unit. -/
def marks (m : Mask) : Nat :=
  (List.range 6).countP (fun b => m.getLsbD b)

/-- Is some current input port related to column j in the local table? -/
def reaches (s : Ports) (m : Mask) (j : Fin 5) : Bool :=
  (s.getLsbD 0 && FanoBlock.table m 0 j) ||
  (s.getLsbD 1 && FanoBlock.table m 1 j) ||
  (s.getLsbD 2 && FanoBlock.table m 2 j)

def step (s : Ports) (m : Mask) : Ports :=
  (if reaches s m 0 then 1 else 0) |||
  (if reaches s m 1 then 2 else 0) |||
  (if reaches s m 2 then 4 else 0)

/-- Failure to reach a closing column means that the marks block all port paths. -/
def blocked (s : Ports) : List Mask → Mask → Bool → Bool
  | [], last, e => !(reaches s last (if e then 4 else 3))
  | m :: ms, last, e => blocked (step s m) ms last e

def cost : List Mask → Mask → Bool → Nat
  | [], last, e => marks last + (if e then 1 else 0)
  | m :: ms, last, e => marks m + cost ms last e

/-- n counts the nonterminal blocks; one more block and the closing edge remain. -/
def Attains (n c : Nat) : Prop :=
  ∃ (ms : List Mask) (last : Mask) (e : Bool),
    ms.length = n ∧ blocked 1 ms last e = true ∧ cost ms last e = c

def Minimum (n c : Nat) : Prop :=
  Attains n c ∧ ∀ d, Attains n d → c ≤ d

end FanoChain


