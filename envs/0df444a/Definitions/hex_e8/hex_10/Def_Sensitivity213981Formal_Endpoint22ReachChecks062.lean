-- Prove2me | Definitions.hex_e8.hex_10.Def_Sensitivity213981Formal_Endpoint22ReachChecks062
-- name    : Sensitivity213981Formal_Endpoint22ReachChecks062
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-27T02:26:34.840312+00:00
-- url     : https://prove2.me/theorems/e8106a39-d7d7-4ef5-85ac-81fdbb1caa13
-- title:
--   Endpoint22 Reach Checks062 — sensitivity certificate definitions
-- statement:
--   The definitions for Endpoint22 Reach Checks062 in the Boolean sensitivity construction. This interface preserves the data, predicates, finite structures, and essential constructor facts of the verified source module. All variables, indexing types, and numerical constants have the meanings specified by these definitions. The subsequent certificate theorems establish the required bounds; this interface adds no unproved assumptions.
--
--   The principal source declarations are `ThreeBoundEndpoint22Reachable.t6_552jobs1`, `ThreeBoundEndpoint22Reachable.t6_552jobs2`, `ThreeBoundEndpoint22Reachable.t6_552jobs`, `ThreeBoundEndpoint22Reachable.t6_553root`, `ThreeBoundEndpoint22Reachable.t6_553jobs0`, `ThreeBoundEndpoint22Reachable.t6_553jobs`, `ThreeBoundEndpoint22Reachable.t6_554root`, `ThreeBoundEndpoint22Reachable.t6_554jobs0`, `ThreeBoundEndpoint22Reachable.t6_554jobs`, `ThreeBoundEndpoint22Reachable.t6_542root`, `ThreeBoundEndpoint22Reachable.t6_555root`, `ThreeBoundEndpoint22Reachable.t6_555jobs0`, together with the remaining tabulated data in this module.
-- source:
--   https://chatgpt.com/library?file_id=libfile_431310a5a24c81918d3f7bda6cf4262b&account_id=personal; verified archive SHA-256 15679de91204c2f0619380925cb21f560610f5a2467627ac5de8715f34ff3ddd; Endpoint22ReachChecks062.lean, lines 1–209.

import Definitions.hex_0d.hex_94.Def_Sensitivity213981Formal_Endpoint22PackedRecordTree
import Definitions.hex_67.hex_cc.Def_Sensitivity213981Formal_Endpoint22ReachPlans065
import Definitions.hex_48.hex_73.Def_Sensitivity213981Formal_Endpoint22ReachPlans066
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

def t6_541root : Job := ⟨plan6549,[],none,⟨15,3,0⟩⟩
def t6_541jobs0 : List Job := [⟨plan6549,[],none,⟨15,3,0⟩⟩]

def t6_541jobs : List Job := t6_541jobs0




def t6_542root : Job := ⟨plan6550,[],none,⟨15,3,0⟩⟩
def t6_542jobs0 : List Job := [⟨plan6550,[],none,⟨15,3,0⟩⟩]

def t6_542jobs : List Job := t6_542jobs0




def t6_543root : Job := ⟨plan6551,[],none,⟨15,3,0⟩⟩
def t6_543jobs0 : List Job := [⟨plan6551,[],none,⟨15,3,0⟩⟩]

def t6_543jobs : List Job := t6_543jobs0




def t6_544root : Job := ⟨plan6280,[],none,⟨15,0,0⟩⟩
def t6_544jobs0 : List Job := [⟨plan6280,[],none,⟨15,0,0⟩⟩]

def t6_544jobs : List Job := t6_544jobs0




def t6_545root : Job := ⟨plan6301,[],none,⟨15,0,0⟩⟩
def t6_545jobs0 : List Job := [⟨plan6301,[],none,⟨15,0,0⟩⟩]

def t6_545jobs : List Job := t6_545jobs0




def t6_546root : Job := ⟨plan6302,[],none,⟨15,0,0⟩⟩
def t6_546jobs0 : List Job := [⟨plan6302,[],none,⟨15,0,0⟩⟩]

def t6_546jobs : List Job := t6_546jobs0




def t6_547root : Job := ⟨plan6303,[],none,⟨15,0,0⟩⟩
def t6_547jobs0 : List Job := [⟨plan6303,[],none,⟨15,0,0⟩⟩]

def t6_547jobs : List Job := t6_547jobs0




def t6_548root : Job := ⟨plan6374,[],none,⟨15,1,0⟩⟩
def t6_548jobs0 : List Job := [⟨plan6374,[],none,⟨15,1,0⟩⟩]

def t6_548jobs : List Job := t6_548jobs0




def t6_549root : Job := ⟨plan6375,[],none,⟨15,1,0⟩⟩
def t6_549jobs0 : List Job := [⟨plan5382,[⟨2,0,2⟩],(some ⟨2,0,2⟩),⟨15,1,(-2)⟩⟩,⟨plan5382,[⟨2,1,1⟩],(some ⟨2,1,1⟩),⟨14,1,(-1)⟩⟩,⟨plan5382,[⟨2,1,2⟩],(some ⟨2,1,2⟩),⟨14,1,(-2)⟩⟩]

def t6_549jobs1 : List Job := [⟨plan5382,[⟨2,2,0⟩],(some ⟨2,2,0⟩),⟨13,1,0⟩⟩]

def t6_549jobs2 : List Job := [⟨plan5382,[⟨2,2,1⟩],(some ⟨2,2,1⟩),⟨13,1,(-1)⟩⟩,⟨plan5382,[⟨2,2,2⟩],(some ⟨2,2,2⟩),⟨13,1,(-2)⟩⟩]

def t6_549jobs : List Job := t6_549jobs0++t6_549jobs1++t6_549jobs2




def t6_550root : Job := ⟨plan6376,[],none,⟨15,1,0⟩⟩
def t6_550jobs0 : List Job := [⟨plan6376,[],none,⟨15,1,0⟩⟩]

def t6_550jobs : List Job := t6_550jobs0




def t6_551root : Job := ⟨plan6377,[],none,⟨15,1,0⟩⟩
def t6_551jobs0 : List Job := [⟨plan5384,[⟨2,0,2⟩],(some ⟨2,0,2⟩),⟨15,1,(-2)⟩⟩,⟨plan5384,[⟨2,1,1⟩],(some ⟨2,1,1⟩),⟨14,1,(-1)⟩⟩]

def t6_551jobs1 : List Job := [⟨plan5384,[⟨2,1,2⟩],(some ⟨2,1,2⟩),⟨14,1,(-2)⟩⟩,⟨plan5384,[⟨2,2,0⟩],(some ⟨2,2,0⟩),⟨13,1,0⟩⟩]

def t6_551jobs2 : List Job := [⟨plan5384,[⟨2,2,1⟩],(some ⟨2,2,1⟩),⟨13,1,(-1)⟩⟩,⟨plan5384,[⟨2,2,2⟩],(some ⟨2,2,2⟩),⟨13,1,(-2)⟩⟩]

def t6_551jobs : List Job := t6_551jobs0++t6_551jobs1++t6_551jobs2




def t6_552root : Job := ⟨plan6378,[],none,⟨15,1,0⟩⟩
def t6_552jobs0 : List Job := [⟨plan5385,[⟨2,0,2⟩],(some ⟨2,0,2⟩),⟨15,1,(-2)⟩⟩,⟨plan5385,[⟨2,1,1⟩],(some ⟨2,1,1⟩),⟨14,1,(-1)⟩⟩,⟨plan5385,[⟨2,1,2⟩],(some ⟨2,1,2⟩),⟨14,1,(-2)⟩⟩]

def t6_552jobs1 : List Job := [⟨plan5385,[⟨2,2,0⟩],(some ⟨2,2,0⟩),⟨13,1,0⟩⟩]

def t6_552jobs2 : List Job := [⟨plan5385,[⟨2,2,1⟩],(some ⟨2,2,1⟩),⟨13,1,(-1)⟩⟩,⟨plan5385,[⟨2,2,2⟩],(some ⟨2,2,2⟩),⟨13,1,(-2)⟩⟩]

def t6_552jobs : List Job := t6_552jobs0++t6_552jobs1++t6_552jobs2




def t6_553root : Job := ⟨plan6379,[],none,⟨15,1,0⟩⟩
def t6_553jobs0 : List Job := [⟨plan6379,[],none,⟨15,1,0⟩⟩]

def t6_553jobs : List Job := t6_553jobs0




def t6_554root : Job := ⟨plan6552,[],none,⟨15,3,0⟩⟩
def t6_554jobs0 : List Job := [⟨plan6552,[],none,⟨15,3,0⟩⟩]

def t6_554jobs : List Job := t6_554jobs0




def t6_555root : Job := ⟨plan6553,[],none,⟨15,3,0⟩⟩
def t6_555jobs0 : List Job := [⟨plan5454,[⟨2,0,3⟩],(some ⟨2,0,3⟩),⟨15,3,(-3)⟩⟩,⟨plan5454,[⟨2,1,2⟩],(some ⟨2,1,2⟩),⟨14,3,(-2)⟩⟩]

def t6_555jobs1 : List Job := [⟨plan5454,[⟨2,1,3⟩],(some ⟨2,1,3⟩),⟨14,3,(-3)⟩⟩]

def t6_555jobs2 : List Job := [⟨plan5454,[⟨2,2,1⟩],(some ⟨2,2,1⟩),⟨13,3,(-1)⟩⟩]

def t6_555jobs3 : List Job := [⟨plan5454,[⟨2,2,2⟩],(some ⟨2,2,2⟩),⟨13,3,(-2)⟩⟩,⟨plan5454,[⟨2,2,3⟩],(some ⟨2,2,3⟩),⟨13,3,(-3)⟩⟩]

def t6_555jobs : List Job := t6_555jobs0++t6_555jobs1++t6_555jobs2++t6_555jobs3




def t6_556root : Job := ⟨plan6554,[],none,⟨15,3,0⟩⟩
def t6_556jobs0 : List Job := [⟨plan5455,[⟨2,0,3⟩],(some ⟨2,0,3⟩),⟨15,3,(-3)⟩⟩,⟨plan5455,[⟨2,1,2⟩],(some ⟨2,1,2⟩),⟨14,3,(-2)⟩⟩,⟨plan5455,[⟨2,1,3⟩],(some ⟨2,1,3⟩),⟨14,3,(-3)⟩⟩,⟨plan5455,[⟨2,2,1⟩],(some ⟨2,2,1⟩),⟨13,3,(-1)⟩⟩]

def t6_556jobs1 : List Job := [⟨plan5455,[⟨2,2,2⟩],(some ⟨2,2,2⟩),⟨13,3,(-2)⟩⟩,⟨plan5455,[⟨2,2,3⟩],(some ⟨2,2,3⟩),⟨13,3,(-3)⟩⟩]

def t6_556jobs : List Job := t6_556jobs0++t6_556jobs1



end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal


