-- Prove2me | Definitions.hex_5f.hex_63.Def_Sensitivity213981Formal_Endpoint22ReachChecks100
-- name    : Sensitivity213981Formal_Endpoint22ReachChecks100
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-27T02:29:20.207781+00:00
-- url     : https://prove2.me/theorems/5f63e814-811e-43fb-919b-5c6be1c08a44
-- title:
--   Endpoint22 Reach Checks100 — sensitivity certificate definitions
-- statement:
--   The definitions for Endpoint22 Reach Checks100 in the Boolean sensitivity construction. This interface preserves the data, predicates, finite structures, and essential constructor facts of the verified source module. All variables, indexing types, and numerical constants have the meanings specified by these definitions. The subsequent certificate theorems establish the required bounds; this interface adds no unproved assumptions.
--
--   The principal source declarations are `ThreeBoundEndpoint22Reachable.t6_846jobs1`, `ThreeBoundEndpoint22Reachable.t6_846jobs2`, `ThreeBoundEndpoint22Reachable.t6_846jobs3`, `ThreeBoundEndpoint22Reachable.t6_846jobs4`, `ThreeBoundEndpoint22Reachable.t6_846jobs5`, `ThreeBoundEndpoint22Reachable.t6_846jobs6`, `ThreeBoundEndpoint22Reachable.t6_846jobs7`, `ThreeBoundEndpoint22Reachable.t6_846root`, `ThreeBoundEndpoint22Reachable.t6_846jobs8`, `ThreeBoundEndpoint22Reachable.t6_846jobs0`, `ThreeBoundEndpoint22Reachable.t6_846jobs`.
-- source:
--   https://chatgpt.com/library?file_id=libfile_431310a5a24c81918d3f7bda6cf4262b&account_id=personal; verified archive SHA-256 15679de91204c2f0619380925cb21f560610f5a2467627ac5de8715f34ff3ddd; Endpoint22ReachChecks100.lean, lines 1–38.

import Definitions.hex_0d.hex_94.Def_Sensitivity213981Formal_Endpoint22PackedRecordTree
import Definitions.hex_62.hex_60.Def_Sensitivity213981Formal_Endpoint22ReachPlans068
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)
open ThreeBoundEndpoint22Packed (tree)

def t6_846root : Job := ⟨plan6611,[],none,⟨15,3,0⟩⟩
def t6_846jobs0 : List Job := [⟨plan3315,[⟨3,0,3⟩,⟨3,0,3⟩],(some ⟨3,0,3⟩),⟨15,3,(-6)⟩⟩,⟨plan3315,[⟨3,0,3⟩,⟨3,1,2⟩],(some ⟨3,1,2⟩),⟨14,3,(-5)⟩⟩,⟨plan3315,[⟨3,0,3⟩,⟨3,1,3⟩],(some ⟨3,1,3⟩),⟨14,3,(-6)⟩⟩,⟨plan3315,[⟨3,0,3⟩,⟨3,2,1⟩],(some ⟨3,2,1⟩),⟨13,3,(-4)⟩⟩,⟨plan3315,[⟨3,0,3⟩,⟨3,2,2⟩],(some ⟨3,2,2⟩),⟨13,3,(-5)⟩⟩,⟨plan3315,[⟨3,0,3⟩,⟨3,2,3⟩],(some ⟨3,2,3⟩),⟨13,3,(-6)⟩⟩,⟨plan3315,[⟨3,0,3⟩,⟨3,3,0⟩],(some ⟨3,3,0⟩),⟨12,3,(-3)⟩⟩,⟨plan3315,[⟨3,0,3⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨12,3,(-4)⟩⟩,⟨plan3315,[⟨3,0,3⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨12,3,(-5)⟩⟩,⟨plan3315,[⟨3,1,2⟩,⟨3,1,2⟩],(some ⟨3,1,2⟩),⟨13,3,(-4)⟩⟩,⟨plan3315,[⟨3,1,2⟩,⟨3,1,3⟩],(some ⟨3,1,3⟩),⟨13,3,(-5)⟩⟩,⟨plan3315,[⟨3,1,2⟩,⟨3,2,1⟩],(some ⟨3,2,1⟩),⟨12,3,(-3)⟩⟩,⟨plan3315,[⟨3,1,2⟩,⟨3,2,2⟩],(some ⟨3,2,2⟩),⟨12,3,(-4)⟩⟩]

def t6_846jobs1 : List Job := [⟨plan3315,[⟨3,1,2⟩,⟨3,2,3⟩],(some ⟨3,2,3⟩),⟨12,3,(-5)⟩⟩,⟨plan3315,[⟨3,1,2⟩,⟨3,3,0⟩],(some ⟨3,3,0⟩),⟨11,3,(-2)⟩⟩,⟨plan3315,[⟨3,1,2⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨11,3,(-3)⟩⟩,⟨plan3315,[⟨3,1,2⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨11,3,(-4)⟩⟩,⟨plan3315,[⟨3,1,3⟩,⟨3,1,3⟩],(some ⟨3,1,3⟩),⟨13,3,(-6)⟩⟩,⟨plan3315,[⟨3,1,3⟩,⟨3,2,1⟩],(some ⟨3,2,1⟩),⟨12,3,(-4)⟩⟩]

def t6_846jobs2 : List Job := [⟨plan3315,[⟨3,1,3⟩,⟨3,2,2⟩],(some ⟨3,2,2⟩),⟨12,3,(-5)⟩⟩,⟨plan3315,[⟨3,1,3⟩,⟨3,2,3⟩],(some ⟨3,2,3⟩),⟨12,3,(-6)⟩⟩,⟨plan3315,[⟨3,1,3⟩,⟨3,3,0⟩],(some ⟨3,3,0⟩),⟨11,3,(-3)⟩⟩]

def t6_846jobs3 : List Job := [⟨plan3315,[⟨3,1,3⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨11,3,(-4)⟩⟩,⟨plan3315,[⟨3,1,3⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨11,3,(-5)⟩⟩,⟨plan3315,[⟨3,2,1⟩,⟨3,2,1⟩],(some ⟨3,2,1⟩),⟨11,3,(-2)⟩⟩,⟨plan3315,[⟨3,2,1⟩,⟨3,2,2⟩],(some ⟨3,2,2⟩),⟨11,3,(-3)⟩⟩]

def t6_846jobs4 : List Job := [⟨plan3315,[⟨3,2,1⟩,⟨3,2,3⟩],(some ⟨3,2,3⟩),⟨11,3,(-4)⟩⟩,⟨plan3315,[⟨3,2,1⟩,⟨3,3,0⟩],(some ⟨3,3,0⟩),⟨10,3,(-1)⟩⟩,⟨plan3315,[⟨3,2,1⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨10,3,(-2)⟩⟩,⟨plan3315,[⟨3,2,1⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨10,3,(-3)⟩⟩]

def t6_846jobs5 : List Job := [⟨plan3315,[⟨3,2,2⟩,⟨3,2,2⟩],(some ⟨3,2,2⟩),⟨11,3,(-4)⟩⟩,⟨plan3315,[⟨3,2,2⟩,⟨3,2,3⟩],(some ⟨3,2,3⟩),⟨11,3,(-5)⟩⟩]

def t6_846jobs6 : List Job := [⟨plan3315,[⟨3,2,2⟩,⟨3,3,0⟩],(some ⟨3,3,0⟩),⟨10,3,(-2)⟩⟩,⟨plan3315,[⟨3,2,2⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨10,3,(-3)⟩⟩,⟨plan3315,[⟨3,2,2⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨10,3,(-4)⟩⟩,⟨plan3315,[⟨3,2,3⟩,⟨3,2,3⟩],(some ⟨3,2,3⟩),⟨11,3,(-6)⟩⟩]

def t6_846jobs7 : List Job := [⟨plan3315,[⟨3,2,3⟩,⟨3,3,0⟩],(some ⟨3,3,0⟩),⟨10,3,(-3)⟩⟩,⟨plan3315,[⟨3,2,3⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨10,3,(-4)⟩⟩,⟨plan3315,[⟨3,2,3⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨10,3,(-5)⟩⟩,⟨plan3315,[⟨3,3,0⟩,⟨3,3,0⟩],(some ⟨3,3,0⟩),⟨9,3,0⟩⟩,⟨plan3315,[⟨3,3,0⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨9,3,(-1)⟩⟩,⟨plan3315,[⟨3,3,0⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨9,3,(-2)⟩⟩]

def t6_846jobs8 : List Job := [⟨plan3315,[⟨3,3,1⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨9,3,(-2)⟩⟩,⟨plan3315,[⟨3,3,1⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨9,3,(-3)⟩⟩,⟨plan3315,[⟨3,3,2⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨9,3,(-4)⟩⟩]

def t6_846jobs : List Job := t6_846jobs0++t6_846jobs1++t6_846jobs2++t6_846jobs3++t6_846jobs4++t6_846jobs5++t6_846jobs6++t6_846jobs7++t6_846jobs8



end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal


