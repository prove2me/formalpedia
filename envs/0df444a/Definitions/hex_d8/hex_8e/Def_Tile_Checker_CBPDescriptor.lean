-- Prove2me | Definitions.hex_d8.hex_8e.Def_Tile_Checker_CBPDescriptor
-- name    : Tile_Checker_CBPDescriptor
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:09:13.379831+00:00
-- url     : https://prove2.me/theorems/d88e9046-ca56-45c2-be48-41c142d817c8
-- title:
--   Tile.Checker.CBPDescriptor
-- statement:
--   Shared CBP namespace and store-class grammar.
--
--   Definition layer of module `Tile.Checker.CBPDescriptor` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/CBPDescriptor.lean

import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace Tile.Checker.CBPDescriptor

/-- Non-store role heads, after the BF0 namespace delimiter. -/
inductive Head where
  | edge
  | guide
  | northb
  | northc
  | northd
  | northe
  | northl
  | northn
  | northo
  | northq
  | northr
  | northsa
  | bridge
  | reset
  deriving DecidableEq

/-- The role-specific portion after the colon. -/
def Head.suffix : Head → String
  | .edge => "e"
  | .guide => "g"
  | .northb => "north[north17[base,b"
  | .northc => "north[north17[base,c"
  | .northd => "north[north17[base,d"
  | .northe => "north[north17[base,e"
  | .northl => "north[north17[base,l"
  | .northn => "north[north17[base,n"
  | .northo => "north[north17[base,o"
  | .northq => "north[north17[base,q"
  | .northr => "north[north17[base,r"
  | .northsa => "north[north17[base,sa"
  | .bridge => "north[north17[br"
  | .reset => "r"

/-- A non-store head always retains its namespace delimiter. -/
def Head.text (h : Head) : String := ":" ++ h.suffix

/-- The twenty source store roles, separated by parity, read/write bits and
store tail; the class ordinal is a projection of this role. -/
inductive StoreRole : Bool → Type where
  | e_r0_w0_sa_sb : StoreRole false
  | e_r0_w0_sb_sc : StoreRole false
  | e_r0_w1_sa_sb : StoreRole false
  | e_r0_w1_sb_sc : StoreRole false
  | e_r1_w0_sa_sb : StoreRole false
  | e_r1_w0_sb_sc : StoreRole false
  | e_r1_w1_sa_sb : StoreRole false
  | e_r1_w1_sb_sc : StoreRole false
  | o_r0_w0_sb_sc : StoreRole true
  | o_r0_w0_sa_sa2 : StoreRole true
  | o_r0_w0_sa_sb : StoreRole true
  | o_r0_w1_sb_sc : StoreRole true
  | o_r0_w1_sa_sa2 : StoreRole true
  | o_r0_w1_sa_sb : StoreRole true
  | o_r1_w0_sb_sc : StoreRole true
  | o_r1_w0_sa_sa2 : StoreRole true
  | o_r1_w0_sa_sb : StoreRole true
  | o_r1_w1_sb_sc : StoreRole true
  | o_r1_w1_sa_sa2 : StoreRole true
  | o_r1_w1_sa_sb : StoreRole true

/-- The original class index associated with a store role. -/
def StoreRole.classIndex : {odd : Bool} → StoreRole odd → Nat
  | _, .e_r0_w0_sa_sb => 112
  | _, .e_r0_w0_sb_sc => 123
  | _, .e_r0_w1_sa_sb => 184
  | _, .e_r0_w1_sb_sc => 185
  | _, .e_r1_w0_sa_sb => 235
  | _, .e_r1_w0_sb_sc => 236
  | _, .e_r1_w1_sa_sb => 286
  | _, .e_r1_w1_sb_sc => 287
  | _, .o_r0_w0_sb_sc => 7
  | _, .o_r0_w0_sa_sa2 => 116
  | _, .o_r0_w0_sa_sb => 127
  | _, .o_r0_w1_sb_sc => 138
  | _, .o_r0_w1_sa_sa2 => 194
  | _, .o_r0_w1_sa_sb => 195
  | _, .o_r1_w0_sb_sc => 196
  | _, .o_r1_w0_sa_sa2 => 251
  | _, .o_r1_w0_sa_sb => 252
  | _, .o_r1_w1_sb_sc => 253
  | _, .o_r1_w1_sa_sa2 => 308
  | _, .o_r1_w1_sa_sb => 309

/-- Parity, read bit, write bit and tail of a source store role. -/
def StoreRole.fields : {odd : Bool} → StoreRole odd → String × Bool × Bool × String
  | _, .e_r0_w0_sa_sb => ("e", false, false, "sa-sb")
  | _, .e_r0_w0_sb_sc => ("e", false, false, "sb-sc")
  | _, .e_r0_w1_sa_sb => ("e", false, true, "sa-sb")
  | _, .e_r0_w1_sb_sc => ("e", false, true, "sb-sc")
  | _, .e_r1_w0_sa_sb => ("e", true, false, "sa-sb")
  | _, .e_r1_w0_sb_sc => ("e", true, false, "sb-sc")
  | _, .e_r1_w1_sa_sb => ("e", true, true, "sa-sb")
  | _, .e_r1_w1_sb_sc => ("e", true, true, "sb-sc")
  | _, .o_r0_w0_sb_sc => ("o", false, false, "sb-sc")
  | _, .o_r0_w0_sa_sa2 => ("o", false, false, "sa-sa2")
  | _, .o_r0_w0_sa_sb => ("o", false, false, "sa-sb")
  | _, .o_r0_w1_sb_sc => ("o", false, true, "sb-sc")
  | _, .o_r0_w1_sa_sa2 => ("o", false, true, "sa-sa2")
  | _, .o_r0_w1_sa_sb => ("o", false, true, "sa-sb")
  | _, .o_r1_w0_sb_sc => ("o", true, false, "sb-sc")
  | _, .o_r1_w0_sa_sa2 => ("o", true, false, "sa-sa2")
  | _, .o_r1_w0_sa_sb => ("o", true, false, "sa-sb")
  | _, .o_r1_w1_sb_sc => ("o", true, true, "sb-sc")
  | _, .o_r1_w1_sa_sa2 => ("o", true, true, "sa-sa2")
  | _, .o_r1_w1_sa_sb => ("o", true, true, "sa-sb")

/-- Source payload construction after the fixed BF0 namespace: two station
placeholders, two bit fields, and the role's fixed tail. -/
def StoreRole.body {odd : Bool} (r : StoreRole odd) : String :=
  let f := r.fields
  "north[north17[base,store[" ++ f.1 ++ "," ++ f.1 ++ ":k{0}," ++
    (if f.2.1 then "1" else "0") ++ "," ++
    (if f.2.2.1 then "1" else "0") ++ "," ++ f.1 ++ ":k{1}," ++ f.2.2.2 ++ "]]]"

/-- The namespace is fixed independently of every variable store field. -/
def StoreRole.text {odd : Bool} (r : StoreRole odd) : String :=
  "c43-r1-BF0:" ++ r.body

/-- A store template can only occupy its original role's class index. -/
inductive Template (odd : Bool) : Nat → Type where
  | nonStore {i : Nat} (arity : Nat) (keyMode : Bool) (head : Head) (body : String) :
      Template odd i
  | store (role : StoreRole odd) : Template odd role.classIndex

/-- Preserve arity, key mode and text as the existing public triple. -/
def Template.render {odd : Bool} : (i : Nat) → Template odd i → Nat × Bool × String
  | _, .nonStore ar km h body => (ar, km, "c43-r1-BF0" ++ h.text ++ body)
  | _, .store role => (2, false, role.text)

/-- Complete structural alternatives needed by the store-class proof. -/
def TemplateShape (odd : Bool) (i : Nat) (value : Nat × Bool × String) : Prop :=
  (∃ (ar : Nat) (km : Bool) (h : Head) (body : String),
    value = (ar, km, "c43-r1-BF0" ++ h.text ++ body)) ∨
  (∃ role : StoreRole odd, i = role.classIndex ∧ value = (2, false, role.text))

/-- The four namespace alternatives for route-private entries. -/
inductive Private where
  | nonStore (head : Head) (body : String)
  | fup (body : String)
  | lft (odd : Bool)

/-- The original two lift entry spellings. -/
def lftText (odd : Bool) : String :=
  let p := if odd then "o" else "e"
  "c43-r1-north[north17[base,lo[" ++ p ++ "," ++ p ++ ":kLFT1.H,3]]]"

/-- Source rendering with no raw-label alternative. -/
def Private.render : Private → String
  | .nonStore h body => "c43-r1-BF0" ++ h.text ++ body
  | .fup body => "c43-r1-FUP0:" ++ body
  | .lft odd => lftText odd

end Tile.Checker.CBPDescriptor


