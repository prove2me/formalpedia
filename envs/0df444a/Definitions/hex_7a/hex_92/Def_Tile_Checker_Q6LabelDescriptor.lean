-- Prove2me | Definitions.hex_7a.hex_92.Def_Tile_Checker_Q6LabelDescriptor
-- name    : Tile_Checker_Q6LabelDescriptor
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:14:44.078744+00:00
-- url     : https://prove2.me/theorems/7a926a28-d291-4bb7-8897-b18ba49c59a6
-- title:
--   Tile.Checker.Q6LabelDescriptor
-- statement:
--   Q6E role descriptors.
--
--   Definition layer of module `Tile.Checker.Q6LabelDescriptor` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/Q6LabelDescriptor.lean

import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace Tile.Checker.Q6LabelDescriptor

def prefixes16 : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'R', 'E', 'T', '-', 'e', 'v', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'e', 'v'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'i', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'w', 'o', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '[', 'b', 'a', 'c'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'b', 'r', 'i', 'd'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'h', 'e', 'a', 'd'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'l', 'o', 'w', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'w', 'e', 's', 't'],
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '['],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', '2', '-', 'p', 'o', 'r', 't', '[', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'a', 'r', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'l', 'o', 'w'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't', 'a', 'i'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'u', 'p', 'p'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'w', 'e', 's'],
    ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['],
    ['Q', '6', 'S', 'E', 'R', '-', 'i', 'n', 's', 't', 'a', 'n', 'c', 'e', ':', 's']]

def premiseStems : List (List Char) :=
  [['S', 'E', 'E', 'D', ':'],
    ['c', '4', '3', '-', 'r', '1', '-', 'D', 'R', 'P', ':'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
        '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'T', 'D', 'N',
        '.', '1', '2', ',', '3', ']', ']', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
        '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'Q', '6', 'S',
        'E', 'R', '.', 'H', 'E', 'A', 'D', ',', '3', ']', ']', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 't', '[', 'D', ',', 'g', 'a', 't', 'e', ']', '#',
        's', 'i', 'd', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'w', 'i', 'n', '-', 'c', 'l', 'i', 'm', 'b', '[', 'i', 'n',
        ']', '#', 's', 'i', 'd', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'],
    ['c', '4', '3', '-', 'r', '1', '-', 'R', '5', '-', 'c', 'e', 'n', 't', 'r', 'e', '-', 'p', 'o',
        'r', 't', '['],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'R', '5', '-', 'a', 'p', 'e', 'x',
        '3', '9', ',']]

def Shape (s : String) : Prop :=
  (∃ p ∈ prefixes16, ∃ rest, s.toList = p ++ rest) ∧
    (s.toList.getLast? = some ']' ∨ s.toList.getLast? = some 'k') ∧
    (∀ q ∈ premiseStems, ¬ q <+: s.toList ∧ ¬ s.toList <+: q)

/-- The finite role grammar; each constructor fixes a separating head. -/
inductive Head where
  | retEven
  | sealEven
  | sealMark
  | directReturn
  | double
  | workingReset
  | backwrite
  | edgeQ6
  | edgeBridge
  | edgeGuide
  | edgeHead
  | edgeLower
  | edgeTail
  | edgeWest
  | guideFork
  | guideIn
  | resetArrive
  | resetLower
  | resetTailFork
  | resetUpper
  | resetWestIn
  | down
  | northBi
  | northBranch
  | northCp
  | northD
  | northEvenDrop
  | northEvenJog
  | northLn
  | northNp
  | northOddRepair
  | northQ
  | northReturn
  | northSa
  | northStore
  | northBridge
  | loEvenProbe
  | loEvenSerial
  | loOddProbe
  | resetDormantEven
  | resetDormantOdd
  | resetTerminalEven
  | resetTerminalOdd
  | resetComplete
  deriving DecidableEq

/-- The source spelling of a role head, before its interior payload. -/
def Head.text : Head → String
  | .retEven => "c43-r1-Q6RET-even["
  | .sealEven => "c43-r1-Q6SEAL-even["
  | .sealMark => "c43-r1-Q6SEAL-mark["
  | .directReturn => "c43-r1-Q6SER-direct-return-even["
  | .double => "c43-r1-Q6SER-double-"
  | .workingReset => "c43-r1-Q6SER-working-reset-even["
  | .backwrite => "c43-r1-Q6SER[backwrite,"
  | .edgeQ6 => "c43-r1-edge[Q6SE"
  | .edgeBridge => "c43-r1-edge[bridge,"
  | .edgeGuide => "c43-r1-edge[guide,"
  | .edgeHead => "c43-r1-edge[head,"
  | .edgeLower => "c43-r1-edge[lower,"
  | .edgeTail => "c43-r1-edge[tail,"
  | .edgeWest => "c43-r1-edge[west,"
  | .guideFork => "c43-r1-guide-fork["
  | .guideIn => "c43-r1-guide-in["
  | .resetArrive => "c43-r1-reset-arrive["
  | .resetLower => "c43-r1-reset-lower["
  | .resetTailFork => "c43-r1-reset-tail-fork["
  | .resetUpper => "c43-r1-reset-upper["
  | .resetWestIn => "c43-r1-reset-west-in["
  | .down => "z9-down[z9-down["
  | .northBi => "c43-r1-north[north17[base,bi["
  | .northBranch => "c43-r1-north[north17[base,branch["
  | .northCp => "c43-r1-north[north17[base,cp["
  | .northD => "c43-r1-north[north17[base,d["
  | .northEvenDrop => "c43-r1-north[north17[base,even-drop["
  | .northEvenJog => "c43-r1-north[north17[base,even-jog["
  | .northLn => "c43-r1-north[north17[base,ln["
  | .northNp => "c43-r1-north[north17[base,np["
  | .northOddRepair => "c43-r1-north[north17[base,odd-repair["
  | .northQ => "c43-r1-north[north17[base,q["
  | .northReturn => "c43-r1-north[north17[base,return["
  | .northSa => "c43-r1-north[north17[base,sa["
  | .northStore => "c43-r1-north[north17[base,store["
  | .northBridge => "c43-r1-north[north17[bridge,"
  | .loEvenProbe => "c43-r1-north[north17[base,lo[e,e:kPROBE6."
  | .loEvenSerial => "c43-r1-north[north17[base,lo[e,e:kQ6SER."
  | .loOddProbe => "c43-r1-north[north17[base,lo[o,o:kPROBE6."
  | .resetDormantEven => "c43-r1-reset-start[e,dormant-"
  | .resetDormantOdd => "c43-r1-reset-start[o,dormant-"
  | .resetTerminalEven => "c43-r1-reset-start[e,terminal"
  | .resetTerminalOdd => "c43-r1-reset-start[o,terminal"
  | .resetComplete => "c43-r1-reset-start[e,Q6SER-complete"

/-- The four ordinary intervals between the exact dictionary entries.
Their finite offsets are primitive position data; no leaf carries a proof
that a spelling differs from one of the distinguished labels. -/
inductive OrdinaryIndex where
  | before (offset : Fin 99706)
  | beforeContinue (offset : Fin 7)
  | betweenContinue (offset : Fin 490)
  | afterContinue (offset : Fin 2198)

/-- Absolute zero-based position of an ordinary interval offset. -/
def OrdinaryIndex.val : OrdinaryIndex → Nat
  | .before k => k.val
  | .beforeContinue k => 99707 + k.val
  | .betweenContinue k => 99715 + k.val
  | .afterContinue k => 100206 + k.val

/-- Distinguished labels are the only constructors available at their
original positions; ordinary roles occupy the four disjoint intervals. -/
inductive Descriptor : Nat → Type where
  | ordinary (i : OrdinaryIndex) (head : Head) (payload : String) : Descriptor i.val
  | r2Port : Descriptor 99706
  | continueEven : Descriptor 99714
  | continueOdd : Descriptor 100205
  | seed : Descriptor 102404

/-- Render by constructors, retaining the original source spellings. -/
def render : (i : Nat) → Descriptor i → String
  | _, .ordinary _ h body => h.text ++ body ++ "]"
  | _, .r2Port => "c43-r1-r2-port[]"
  | _, .continueEven => "c43-r1-reset-start[e,continue]"
  | _, .continueOdd => "c43-r1-reset-start[o,continue]"
  | _, .seed => "Q6SER-instance:seed-link"

end Tile.Checker.Q6LabelDescriptor


