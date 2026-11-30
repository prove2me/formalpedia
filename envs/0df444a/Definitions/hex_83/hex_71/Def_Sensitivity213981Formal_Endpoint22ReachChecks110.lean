-- Prove2me | Definitions.hex_83.hex_71.Def_Sensitivity213981Formal_Endpoint22ReachChecks110
-- name    : Sensitivity213981Formal_Endpoint22ReachChecks110
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-27T02:29:25.776469+00:00
-- url     : https://prove2.me/theorems/8371d42b-4655-46ab-b84f-8a92c095d59e
-- title:
--   Endpoint22 Reach Checks110 — sensitivity certificate definitions
-- statement:
--   The definitions for Endpoint22 Reach Checks110 in the Boolean sensitivity construction. This interface preserves the data, predicates, finite structures, and essential constructor facts of the verified source module. All variables, indexing types, and numerical constants have the meanings specified by these definitions. The subsequent certificate theorems establish the required bounds; this interface adds no unproved assumptions.
--
--   The principal source declarations are `ThreeBoundEndpoint22Reachable.t6_865jobs7`, `ThreeBoundEndpoint22Reachable.t6_865jobs8`, `ThreeBoundEndpoint22Reachable.t6_865jobs`, `ThreeBoundEndpoint22Reachable.t6_866root`, `ThreeBoundEndpoint22Reachable.t6_866jobs0`, `ThreeBoundEndpoint22Reachable.t6_866jobs1`, `ThreeBoundEndpoint22Reachable.t6_866jobs2`, `ThreeBoundEndpoint22Reachable.t6_866jobs3`, `ThreeBoundEndpoint22Reachable.t6_866jobs4`, `ThreeBoundEndpoint22Reachable.t6_866jobs`, `ThreeBoundEndpoint22Reachable.t6_867root`, `ThreeBoundEndpoint22Reachable.t6_867jobs0`, together with the remaining tabulated data in this module.
-- source:
--   https://chatgpt.com/library?file_id=libfile_431310a5a24c81918d3f7bda6cf4262b&account_id=personal; verified archive SHA-256 15679de91204c2f0619380925cb21f560610f5a2467627ac5de8715f34ff3ddd; Endpoint22ReachChecks110.lean, lines 1–104.

import Definitions.hex_0d.hex_94.Def_Sensitivity213981Formal_Endpoint22PackedRecordTree
import Definitions.hex_2d.hex_e6.Def_Sensitivity213981Formal_Endpoint22ReachPlans072
import Definitions.hex_93.hex_15.Def_Sensitivity213981Formal_Endpoint22ReachPlans077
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

def t6_865root : Job := ⟨plan6983,[],none,⟨15,6,0⟩⟩
def t6_865jobs0 : List Job := [⟨plan1580,[⟨3,0,4⟩,⟨3,1,4⟩,⟨10,0,3⟩],(some ⟨10,0,3⟩),⟨14,3,(-11)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,1,4⟩,⟨10,1,2⟩],(some ⟨10,1,2⟩),⟨13,4,(-9)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,1,4⟩,⟨10,1,3⟩],(some ⟨10,1,3⟩),⟨13,3,(-10)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,1,4⟩,⟨10,2,1⟩],(some ⟨10,2,1⟩),⟨12,5,(-7)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,1,4⟩,⟨10,2,2⟩],(some ⟨10,2,2⟩),⟨12,4,(-8)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,1,4⟩,⟨10,2,3⟩],(some ⟨10,2,3⟩),⟨12,3,(-9)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,1,4⟩,⟨10,3,0⟩],(some ⟨10,3,0⟩),⟨11,6,(-5)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,1,4⟩,⟨10,3,1⟩],(some ⟨10,3,1⟩),⟨11,5,(-6)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,1,4⟩,⟨10,3,2⟩],(some ⟨10,3,2⟩),⟨11,4,(-7)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,2,3⟩,⟨10,0,3⟩],(some ⟨10,0,3⟩),⟨13,3,(-10)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,2,3⟩,⟨10,1,2⟩],(some ⟨10,1,2⟩),⟨12,4,(-8)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,2,3⟩,⟨10,1,3⟩],(some ⟨10,1,3⟩),⟨12,3,(-9)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,2,3⟩,⟨10,2,1⟩],(some ⟨10,2,1⟩),⟨11,5,(-6)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,2,3⟩,⟨10,2,2⟩],(some ⟨10,2,2⟩),⟨11,4,(-7)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,2,3⟩,⟨10,2,3⟩],(some ⟨10,2,3⟩),⟨11,3,(-8)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,2,3⟩,⟨10,3,0⟩],(some ⟨10,3,0⟩),⟨10,6,(-4)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,2,3⟩,⟨10,3,1⟩],(some ⟨10,3,1⟩),⟨10,5,(-5)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,2,3⟩,⟨10,3,2⟩],(some ⟨10,3,2⟩),⟨10,4,(-6)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,3,2⟩,⟨10,0,3⟩],(some ⟨10,0,3⟩),⟨12,3,(-9)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,3,2⟩,⟨10,1,2⟩],(some ⟨10,1,2⟩),⟨11,4,(-7)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,3,2⟩,⟨10,1,3⟩],(some ⟨10,1,3⟩),⟨11,3,(-8)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,3,2⟩,⟨10,2,1⟩],(some ⟨10,2,1⟩),⟨10,5,(-5)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,3,2⟩,⟨10,2,2⟩],(some ⟨10,2,2⟩),⟨10,4,(-6)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,3,2⟩,⟨10,2,3⟩],(some ⟨10,2,3⟩),⟨10,3,(-7)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,3,2⟩,⟨10,3,0⟩],(some ⟨10,3,0⟩),⟨9,6,(-3)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,3,2⟩,⟨10,3,1⟩],(some ⟨10,3,1⟩),⟨9,5,(-4)⟩⟩,⟨plan1580,[⟨3,0,4⟩,⟨3,3,2⟩,⟨10,3,2⟩],(some ⟨10,3,2⟩),⟨9,4,(-5)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,1,4⟩,⟨10,0,3⟩],(some ⟨10,0,3⟩),⟨13,3,(-10)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,1,4⟩,⟨10,1,2⟩],(some ⟨10,1,2⟩),⟨12,4,(-8)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,1,4⟩,⟨10,1,3⟩],(some ⟨10,1,3⟩),⟨12,3,(-9)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,1,4⟩,⟨10,2,1⟩],(some ⟨10,2,1⟩),⟨11,5,(-6)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,1,4⟩,⟨10,2,2⟩],(some ⟨10,2,2⟩),⟨11,4,(-7)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,1,4⟩,⟨10,2,3⟩],(some ⟨10,2,3⟩),⟨11,3,(-8)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,1,4⟩,⟨10,3,0⟩],(some ⟨10,3,0⟩),⟨10,6,(-4)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,1,4⟩,⟨10,3,1⟩],(some ⟨10,3,1⟩),⟨10,5,(-5)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,1,4⟩,⟨10,3,2⟩],(some ⟨10,3,2⟩),⟨10,4,(-6)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,2,3⟩,⟨10,0,3⟩],(some ⟨10,0,3⟩),⟨12,3,(-9)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,2,3⟩,⟨10,1,2⟩],(some ⟨10,1,2⟩),⟨11,4,(-7)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,2,3⟩,⟨10,1,3⟩],(some ⟨10,1,3⟩),⟨11,3,(-8)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,2,3⟩,⟨10,2,1⟩],(some ⟨10,2,1⟩),⟨10,5,(-5)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,2,3⟩,⟨10,2,2⟩],(some ⟨10,2,2⟩),⟨10,4,(-6)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,2,3⟩,⟨10,2,3⟩],(some ⟨10,2,3⟩),⟨10,3,(-7)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,2,3⟩,⟨10,3,0⟩],(some ⟨10,3,0⟩),⟨9,6,(-3)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,2,3⟩,⟨10,3,1⟩],(some ⟨10,3,1⟩),⟨9,5,(-4)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,2,3⟩,⟨10,3,2⟩],(some ⟨10,3,2⟩),⟨9,4,(-5)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,3,2⟩,⟨10,0,3⟩],(some ⟨10,0,3⟩),⟨11,3,(-8)⟩⟩]

def t6_865jobs1 : List Job := [⟨plan1580,[⟨3,1,3⟩,⟨3,3,2⟩,⟨10,1,2⟩],(some ⟨10,1,2⟩),⟨10,4,(-6)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,3,2⟩,⟨10,1,3⟩],(some ⟨10,1,3⟩),⟨10,3,(-7)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,3,2⟩,⟨10,2,1⟩],(some ⟨10,2,1⟩),⟨9,5,(-4)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,3,2⟩,⟨10,2,2⟩],(some ⟨10,2,2⟩),⟨9,4,(-5)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,3,2⟩,⟨10,2,3⟩],(some ⟨10,2,3⟩),⟨9,3,(-6)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,3,2⟩,⟨10,3,0⟩],(some ⟨10,3,0⟩),⟨8,6,(-2)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,3,2⟩,⟨10,3,1⟩],(some ⟨10,3,1⟩),⟨8,5,(-3)⟩⟩,⟨plan1580,[⟨3,1,3⟩,⟨3,3,2⟩,⟨10,3,2⟩],(some ⟨10,3,2⟩),⟨8,4,(-4)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,2,2⟩,⟨10,0,3⟩],(some ⟨10,0,3⟩),⟨12,3,(-9)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,2,2⟩,⟨10,1,2⟩],(some ⟨10,1,2⟩),⟨11,4,(-7)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,2,2⟩,⟨10,1,3⟩],(some ⟨10,1,3⟩),⟨11,3,(-8)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,2,2⟩,⟨10,2,1⟩],(some ⟨10,2,1⟩),⟨10,5,(-5)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,2,2⟩,⟨10,2,2⟩],(some ⟨10,2,2⟩),⟨10,4,(-6)⟩⟩]

def t6_865jobs2 : List Job := [⟨plan1580,[⟨3,1,4⟩,⟨3,2,2⟩,⟨10,2,3⟩],(some ⟨10,2,3⟩),⟨10,3,(-7)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,2,2⟩,⟨10,3,0⟩],(some ⟨10,3,0⟩),⟨9,6,(-3)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,2,2⟩,⟨10,3,1⟩],(some ⟨10,3,1⟩),⟨9,5,(-4)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,2,2⟩,⟨10,3,2⟩],(some ⟨10,3,2⟩),⟨9,4,(-5)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,3,1⟩,⟨10,0,3⟩],(some ⟨10,0,3⟩),⟨11,3,(-8)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,3,1⟩,⟨10,1,2⟩],(some ⟨10,1,2⟩),⟨10,4,(-6)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,3,1⟩,⟨10,1,3⟩],(some ⟨10,1,3⟩),⟨10,3,(-7)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,3,1⟩,⟨10,2,1⟩],(some ⟨10,2,1⟩),⟨9,5,(-4)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,3,1⟩,⟨10,2,2⟩],(some ⟨10,2,2⟩),⟨9,4,(-5)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,3,1⟩,⟨10,2,3⟩],(some ⟨10,2,3⟩),⟨9,3,(-6)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,3,1⟩,⟨10,3,0⟩],(some ⟨10,3,0⟩),⟨8,6,(-2)⟩⟩,⟨plan1580,[⟨3,1,4⟩,⟨3,3,1⟩,⟨10,3,1⟩],(some ⟨10,3,1⟩),⟨8,5,(-3)⟩⟩]

def t6_865jobs3 : List Job := [⟨plan1580,[⟨3,1,4⟩,⟨3,3,1⟩,⟨10,3,2⟩],(some ⟨10,3,2⟩),⟨8,4,(-4)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,2,3⟩,⟨10,0,3⟩],(some ⟨10,0,3⟩),⟨11,3,(-8)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,2,3⟩,⟨10,1,2⟩],(some ⟨10,1,2⟩),⟨10,4,(-6)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,2,3⟩,⟨10,1,3⟩],(some ⟨10,1,3⟩),⟨10,3,(-7)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,2,3⟩,⟨10,2,1⟩],(some ⟨10,2,1⟩),⟨9,5,(-4)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,2,3⟩,⟨10,2,2⟩],(some ⟨10,2,2⟩),⟨9,4,(-5)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,2,3⟩,⟨10,2,3⟩],(some ⟨10,2,3⟩),⟨9,3,(-6)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,2,3⟩,⟨10,3,0⟩],(some ⟨10,3,0⟩),⟨8,6,(-2)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,2,3⟩,⟨10,3,1⟩],(some ⟨10,3,1⟩),⟨8,5,(-3)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,2,3⟩,⟨10,3,2⟩],(some ⟨10,3,2⟩),⟨8,4,(-4)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,3,2⟩,⟨10,0,3⟩],(some ⟨10,0,3⟩),⟨10,3,(-7)⟩⟩]

def t6_865jobs4 : List Job := [⟨plan1580,[⟨3,2,2⟩,⟨3,3,2⟩,⟨10,1,2⟩],(some ⟨10,1,2⟩),⟨9,4,(-5)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,3,2⟩,⟨10,1,3⟩],(some ⟨10,1,3⟩),⟨9,3,(-6)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,3,2⟩,⟨10,2,1⟩],(some ⟨10,2,1⟩),⟨8,5,(-3)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,3,2⟩,⟨10,2,2⟩],(some ⟨10,2,2⟩),⟨8,4,(-4)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,3,2⟩,⟨10,2,3⟩],(some ⟨10,2,3⟩),⟨8,3,(-5)⟩⟩]

def t6_865jobs5 : List Job := [⟨plan1580,[⟨3,2,2⟩,⟨3,3,2⟩,⟨10,3,0⟩],(some ⟨10,3,0⟩),⟨7,6,(-1)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,3,2⟩,⟨10,3,1⟩],(some ⟨10,3,1⟩),⟨7,5,(-2)⟩⟩,⟨plan1580,[⟨3,2,2⟩,⟨3,3,2⟩,⟨10,3,2⟩],(some ⟨10,3,2⟩),⟨7,4,(-3)⟩⟩,⟨plan1580,[⟨3,2,3⟩,⟨3,3,1⟩,⟨10,0,3⟩],(some ⟨10,0,3⟩),⟨10,3,(-7)⟩⟩,⟨plan1580,[⟨3,2,3⟩,⟨3,3,1⟩,⟨10,1,2⟩],(some ⟨10,1,2⟩),⟨9,4,(-5)⟩⟩,⟨plan1580,[⟨3,2,3⟩,⟨3,3,1⟩,⟨10,1,3⟩],(some ⟨10,1,3⟩),⟨9,3,(-6)⟩⟩]

def t6_865jobs6 : List Job := [⟨plan1580,[⟨3,2,3⟩,⟨3,3,1⟩,⟨10,2,1⟩],(some ⟨10,2,1⟩),⟨8,5,(-3)⟩⟩,⟨plan1580,[⟨3,2,3⟩,⟨3,3,1⟩,⟨10,2,2⟩],(some ⟨10,2,2⟩),⟨8,4,(-4)⟩⟩,⟨plan1580,[⟨3,2,3⟩,⟨3,3,1⟩,⟨10,2,3⟩],(some ⟨10,2,3⟩),⟨8,3,(-5)⟩⟩,⟨plan1580,[⟨3,2,3⟩,⟨3,3,1⟩,⟨10,3,0⟩],(some ⟨10,3,0⟩),⟨7,6,(-1)⟩⟩,⟨plan1580,[⟨3,2,3⟩,⟨3,3,1⟩,⟨10,3,1⟩],(some ⟨10,3,1⟩),⟨7,5,(-2)⟩⟩,⟨plan1580,[⟨3,2,3⟩,⟨3,3,1⟩,⟨10,3,2⟩],(some ⟨10,3,2⟩),⟨7,4,(-3)⟩⟩]

def t6_865jobs7 : List Job := [⟨plan1580,[⟨3,3,1⟩,⟨3,3,2⟩,⟨10,0,3⟩],(some ⟨10,0,3⟩),⟨9,3,(-6)⟩⟩,⟨plan1580,[⟨3,3,1⟩,⟨3,3,2⟩,⟨10,1,2⟩],(some ⟨10,1,2⟩),⟨8,4,(-4)⟩⟩,⟨plan1580,[⟨3,3,1⟩,⟨3,3,2⟩,⟨10,1,3⟩],(some ⟨10,1,3⟩),⟨8,3,(-5)⟩⟩]

def t6_865jobs8 : List Job := [⟨plan1580,[⟨3,3,1⟩,⟨3,3,2⟩,⟨10,2,1⟩],(some ⟨10,2,1⟩),⟨7,5,(-2)⟩⟩,⟨plan1580,[⟨3,3,1⟩,⟨3,3,2⟩,⟨10,2,2⟩],(some ⟨10,2,2⟩),⟨7,4,(-3)⟩⟩,⟨plan1580,[⟨3,3,1⟩,⟨3,3,2⟩,⟨10,2,3⟩],(some ⟨10,2,3⟩),⟨7,3,(-4)⟩⟩,⟨plan1580,[⟨3,3,1⟩,⟨3,3,2⟩,⟨10,3,0⟩],(some ⟨10,3,0⟩),⟨6,6,0⟩⟩,⟨plan1580,[⟨3,3,1⟩,⟨3,3,2⟩,⟨10,3,1⟩],(some ⟨10,3,1⟩),⟨6,5,(-1)⟩⟩,⟨plan1580,[⟨3,3,1⟩,⟨3,3,2⟩,⟨10,3,2⟩],(some ⟨10,3,2⟩),⟨6,4,(-2)⟩⟩]

def t6_865jobs : List Job := t6_865jobs0++t6_865jobs1++t6_865jobs2++t6_865jobs3++t6_865jobs4++t6_865jobs5++t6_865jobs6++t6_865jobs7++t6_865jobs8




def t6_866root : Job := ⟨plan6984,[],none,⟨15,6,0⟩⟩
def t6_866jobs0 : List Job := [⟨plan3435,[⟨3,0,4⟩,⟨3,0,4⟩],(some ⟨3,0,4⟩),⟨15,6,(-8)⟩⟩,⟨plan3435,[⟨3,0,4⟩,⟨3,1,3⟩],(some ⟨3,1,3⟩),⟨14,6,(-7)⟩⟩,⟨plan3435,[⟨3,0,4⟩,⟨3,1,4⟩],(some ⟨3,1,4⟩),⟨14,6,(-8)⟩⟩,⟨plan3435,[⟨3,0,4⟩,⟨3,2,2⟩],(some ⟨3,2,2⟩),⟨13,6,(-6)⟩⟩,⟨plan3435,[⟨3,0,4⟩,⟨3,2,3⟩],(some ⟨3,2,3⟩),⟨13,6,(-7)⟩⟩,⟨plan3435,[⟨3,0,4⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨12,6,(-5)⟩⟩,⟨plan3435,[⟨3,0,4⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨12,6,(-6)⟩⟩,⟨plan3435,[⟨3,1,3⟩,⟨3,1,3⟩],(some ⟨3,1,3⟩),⟨13,6,(-6)⟩⟩,⟨plan3435,[⟨3,1,3⟩,⟨3,1,4⟩],(some ⟨3,1,4⟩),⟨13,6,(-7)⟩⟩,⟨plan3435,[⟨3,1,3⟩,⟨3,2,2⟩],(some ⟨3,2,2⟩),⟨12,6,(-5)⟩⟩,⟨plan3435,[⟨3,1,3⟩,⟨3,2,3⟩],(some ⟨3,2,3⟩),⟨12,6,(-6)⟩⟩,⟨plan3435,[⟨3,1,3⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨11,6,(-4)⟩⟩,⟨plan3435,[⟨3,1,3⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨11,6,(-5)⟩⟩,⟨plan3435,[⟨3,1,4⟩,⟨3,1,4⟩],(some ⟨3,1,4⟩),⟨13,6,(-8)⟩⟩,⟨plan3435,[⟨3,1,4⟩,⟨3,2,2⟩],(some ⟨3,2,2⟩),⟨12,6,(-6)⟩⟩,⟨plan3435,[⟨3,1,4⟩,⟨3,2,3⟩],(some ⟨3,2,3⟩),⟨12,6,(-7)⟩⟩]

def t6_866jobs1 : List Job := [⟨plan3435,[⟨3,1,4⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨11,6,(-5)⟩⟩,⟨plan3435,[⟨3,1,4⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨11,6,(-6)⟩⟩,⟨plan3435,[⟨3,2,2⟩,⟨3,2,2⟩],(some ⟨3,2,2⟩),⟨11,6,(-4)⟩⟩,⟨plan3435,[⟨3,2,2⟩,⟨3,2,3⟩],(some ⟨3,2,3⟩),⟨11,6,(-5)⟩⟩,⟨plan3435,[⟨3,2,2⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨10,6,(-3)⟩⟩]

def t6_866jobs2 : List Job := [⟨plan3435,[⟨3,2,2⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨10,6,(-4)⟩⟩,⟨plan3435,[⟨3,2,3⟩,⟨3,2,3⟩],(some ⟨3,2,3⟩),⟨11,6,(-6)⟩⟩]

def t6_866jobs3 : List Job := [⟨plan3435,[⟨3,2,3⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨10,6,(-4)⟩⟩,⟨plan3435,[⟨3,2,3⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨10,6,(-5)⟩⟩,⟨plan3435,[⟨3,3,1⟩,⟨3,3,1⟩],(some ⟨3,3,1⟩),⟨9,6,(-2)⟩⟩]

def t6_866jobs4 : List Job := [⟨plan3435,[⟨3,3,1⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨9,6,(-3)⟩⟩,⟨plan3435,[⟨3,3,2⟩,⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨9,6,(-4)⟩⟩]

def t6_866jobs : List Job := t6_866jobs0++t6_866jobs1++t6_866jobs2++t6_866jobs3++t6_866jobs4




def t6_867root : Job := ⟨plan6985,[],none,⟨15,6,0⟩⟩
def t6_867jobs0 : List Job := [⟨plan6985,[],none,⟨15,6,0⟩⟩]

def t6_867jobs : List Job := t6_867jobs0




def t6_868root : Job := ⟨plan7413,[],none,⟨15,10,0⟩⟩
def t6_868jobs0 : List Job := [⟨plan7413,[],none,⟨15,10,0⟩⟩]

def t6_868jobs : List Job := t6_868jobs0




def t6_869root : Job := ⟨plan7414,[],none,⟨15,10,0⟩⟩
def t6_869jobs0 : List Job := [⟨plan5884,[⟨3,0,5⟩],(some ⟨3,0,5⟩),⟨15,10,(-5)⟩⟩,⟨plan5884,[⟨3,1,4⟩],(some ⟨3,1,4⟩),⟨14,10,(-4)⟩⟩,⟨plan5884,[⟨3,2,3⟩],(some ⟨3,2,3⟩),⟨13,10,(-3)⟩⟩]

def t6_869jobs1 : List Job := [⟨plan5884,[⟨3,3,2⟩],(some ⟨3,3,2⟩),⟨12,10,(-2)⟩⟩]

def t6_869jobs : List Job := t6_869jobs0++t6_869jobs1




def t6_870root : Job := ⟨plan7415,[],none,⟨15,10,0⟩⟩
def t6_870jobs0 : List Job := [⟨plan7415,[],none,⟨15,10,0⟩⟩]

def t6_870jobs : List Job := t6_870jobs0



end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal


