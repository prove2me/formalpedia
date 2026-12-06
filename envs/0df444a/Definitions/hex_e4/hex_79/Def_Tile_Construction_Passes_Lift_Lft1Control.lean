-- Prove2me | Definitions.hex_e4.hex_79.Def_Tile_Construction_Passes_Lift_Lft1Control
-- name    : Tile_Construction_Passes_Lift_Lft1Control
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:10:06.097833+00:00
-- url     : https://prove2.me/theorems/e479176d-6f06-46c2-bc7a-7d690aebbb39
-- title:
--   Tile.Construction.Passes.Lift.Lft1Control
-- statement:
--   Bounded R4/R5 LIFT_1 control.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.Lft1Control` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lft1Control.lean

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Control

abbrev State := Fin 161

/-- The two productive mode receipts and the absorbing bad receipt. -/
inductive FinalKey where
  | D | T | dormantBad
  deriving DecidableEq, Repr

/-- Source minimizer names: refinement classes, unique header, and finals. -/
inductive StateName where
  | q (classId : Nat)
  | header
  | final (key : FinalKey)
  deriving DecidableEq, Repr

/-- A bit level Mealy row in the source minimizer's lexical state order. -/
structure Row where
  out0 : Bool
  next0 : State
  out1 : Bool
  next1 : State
  name : StateName
  finalKey : Option FinalKey
  deriving DecidableEq, Repr

def rows0 : Array Row := #[
  { out0 := false, next0 := ⟨0, by decide⟩, out1 := true, next1 := ⟨0, by decide⟩,
      name := .final .D, finalKey := some .D },
  { out0 := false, next0 := ⟨1, by decide⟩, out1 := true, next1 := ⟨1, by decide⟩,
      name := .final .T, finalKey := some .T },
  { out0 := false, next0 := ⟨2, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩,
      name := .final .dormantBad, finalKey := some .dormantBad },
  { out0 := false, next0 := ⟨2, by decide⟩, out1 := true, next1 := ⟨36, by decide⟩, name := .header,
      finalKey := none },
  { out0 := false, next0 := ⟨76, by decide⟩, out1 := true, next1 := ⟨76, by decide⟩, name := .q 0,
      finalKey := none },
  { out0 := false, next0 := ⟨114, by decide⟩, out1 := true, next1 := ⟨114, by decide⟩, name := .q 1,
      finalKey := none },
  { out0 := false, next0 := ⟨104, by decide⟩, out1 := true, next1 := ⟨34, by decide⟩, name := .q 10,
      finalKey := none },
  { out0 := false, next0 := ⟨97, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 100,
      finalKey := none },
  { out0 := false, next0 := ⟨59, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 101,
      finalKey := none },
  { out0 := false, next0 := ⟨15, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 102,
      finalKey := none },
  { out0 := false, next0 := ⟨57, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 103,
      finalKey := none },
  { out0 := false, next0 := ⟨30, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 104,
      finalKey := none },
  { out0 := false, next0 := ⟨99, by decide⟩, out1 := true, next1 := ⟨99, by decide⟩, name := .q 105,
      finalKey := none },
  { out0 := false, next0 := ⟨71, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 106,
      finalKey := none },
  { out0 := false, next0 := ⟨155, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 107,
      finalKey := none },
  { out0 := false, next0 := ⟨121, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩,
      name := .q 108, finalKey := none },
  { out0 := false, next0 := ⟨22, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 109,
      finalKey := none },
  { out0 := false, next0 := ⟨54, by decide⟩, out1 := true, next1 := ⟨62, by decide⟩, name := .q 11,
      finalKey := none },
  { out0 := false, next0 := ⟨129, by decide⟩, out1 := true, next1 := ⟨129, by decide⟩,
      name := .q 110, finalKey := none },
  { out0 := false, next0 := ⟨125, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 111,
      finalKey := none },
  { out0 := false, next0 := ⟨23, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 112,
      finalKey := none },
  { out0 := false, next0 := ⟨158, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 113,
      finalKey := none },
  { out0 := false, next0 := ⟨133, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 114,
      finalKey := none },
  { out0 := false, next0 := ⟨0, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 115,
      finalKey := none },
  { out0 := false, next0 := ⟨81, by decide⟩, out1 := true, next1 := ⟨31, by decide⟩, name := .q 116,
      finalKey := none },
  { out0 := false, next0 := ⟨69, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 117,
      finalKey := none },
  { out0 := false, next0 := ⟨97, by decide⟩, out1 := true, next1 := ⟨135, by decide⟩,
      name := .q 118, finalKey := none },
  { out0 := false, next0 := ⟨131, by decide⟩, out1 := true, next1 := ⟨131, by decide⟩,
      name := .q 119, finalKey := none },
  { out0 := false, next0 := ⟨63, by decide⟩, out1 := true, next1 := ⟨63, by decide⟩, name := .q 12,
      finalKey := none },
  { out0 := false, next0 := ⟨79, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 120,
      finalKey := none },
  { out0 := false, next0 := ⟨102, by decide⟩, out1 := true, next1 := ⟨149, by decide⟩,
      name := .q 121, finalKey := none },
  { out0 := false, next0 := ⟨49, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 122,
      finalKey := none },
  { out0 := false, next0 := ⟨37, by decide⟩, out1 := true, next1 := ⟨37, by decide⟩, name := .q 123,
      finalKey := none },
  { out0 := false, next0 := ⟨48, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 124,
      finalKey := none },
  { out0 := false, next0 := ⟨92, by decide⟩, out1 := true, next1 := ⟨132, by decide⟩,
      name := .q 125, finalKey := none },
  { out0 := false, next0 := ⟨75, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 126,
      finalKey := none },
  { out0 := false, next0 := ⟨26, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 127,
      finalKey := none },
  { out0 := false, next0 := ⟨86, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 128,
      finalKey := none },
  { out0 := false, next0 := ⟨96, by decide⟩, out1 := true, next1 := ⟨106, by decide⟩,
      name := .q 129, finalKey := none },
  { out0 := false, next0 := ⟨119, by decide⟩, out1 := true, next1 := ⟨65, by decide⟩, name := .q 13,
      finalKey := none },
  { out0 := false, next0 := ⟨131, by decide⟩, out1 := true, next1 := ⟨67, by decide⟩,
      name := .q 130, finalKey := none },
  { out0 := false, next0 := ⟨29, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 132,
      finalKey := none },
  { out0 := false, next0 := ⟨60, by decide⟩, out1 := true, next1 := ⟨160, by decide⟩,
      name := .q 133, finalKey := none },
  { out0 := false, next0 := ⟨110, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 134,
      finalKey := none },
  { out0 := false, next0 := ⟨111, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 135,
      finalKey := none },
  { out0 := false, next0 := ⟨118, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩,
      name := .q 136, finalKey := none },
  { out0 := false, next0 := ⟨138, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 137,
      finalKey := none },
  { out0 := false, next0 := ⟨52, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 138,
      finalKey := none },
  { out0 := false, next0 := ⟨42, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 139,
      finalKey := none },
  { out0 := false, next0 := ⟨145, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 14,
      finalKey := none },
  { out0 := false, next0 := ⟨147, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 140,
      finalKey := none },
  { out0 := false, next0 := ⟨87, by decide⟩, out1 := true, next1 := ⟨99, by decide⟩, name := .q 141,
      finalKey := none },
  { out0 := false, next0 := ⟨127, by decide⟩, out1 := true, next1 := ⟨67, by decide⟩,
      name := .q 142, finalKey := none },
  { out0 := false, next0 := ⟨55, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 143,
      finalKey := none },
  { out0 := false, next0 := ⟨57, by decide⟩, out1 := true, next1 := ⟨57, by decide⟩, name := .q 144,
      finalKey := none },
  { out0 := false, next0 := ⟨104, by decide⟩, out1 := true, next1 := ⟨107, by decide⟩,
      name := .q 145, finalKey := none },
  { out0 := false, next0 := ⟨104, by decide⟩, out1 := true, next1 := ⟨104, by decide⟩,
      name := .q 146, finalKey := none },
  { out0 := false, next0 := ⟨8, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 147,
      finalKey := none },
  { out0 := false, next0 := ⟨97, by decide⟩, out1 := true, next1 := ⟨53, by decide⟩, name := .q 148,
      finalKey := none },
  { out0 := false, next0 := ⟨141, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩,
      name := .q 149, finalKey := none },
  { out0 := false, next0 := ⟨84, by decide⟩, out1 := true, next1 := ⟨84, by decide⟩, name := .q 15,
      finalKey := none },
  { out0 := false, next0 := ⟨122, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩,
      name := .q 150, finalKey := none },
  { out0 := false, next0 := ⟨84, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 151,
      finalKey := none },
  { out0 := false, next0 := ⟨77, by decide⟩, out1 := true, next1 := ⟨77, by decide⟩, name := .q 152,
      finalKey := none }
]

@[simp] theorem rows0_size : rows0.size = 64 := by simp [rows0]

def rows1 : Array Row := #[
  { out0 := false, next0 := ⟨58, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 153,
      finalKey := none },
  { out0 := false, next0 := ⟨27, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 154,
      finalKey := none },
  { out0 := true, next0 := ⟨96, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 155,
      finalKey := none },
  { out0 := false, next0 := ⟨153, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩,
      name := .q 156, finalKey := none },
  { out0 := false, next0 := ⟨159, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 158,
      finalKey := none },
  { out0 := false, next0 := ⟨81, by decide⟩, out1 := true, next1 := ⟨81, by decide⟩, name := .q 159,
      finalKey := none },
  { out0 := false, next0 := ⟨43, by decide⟩, out1 := true, next1 := ⟨43, by decide⟩, name := .q 16,
      finalKey := none },
  { out0 := false, next0 := ⟨144, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩,
      name := .q 160, finalKey := none },
  { out0 := false, next0 := ⟨44, by decide⟩, out1 := true, next1 := ⟨44, by decide⟩, name := .q 17,
      finalKey := none },
  { out0 := false, next0 := ⟨89, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 18,
      finalKey := none },
  { out0 := false, next0 := ⟨46, by decide⟩, out1 := true, next1 := ⟨46, by decide⟩, name := .q 19,
      finalKey := none },
  { out0 := false, next0 := ⟨104, by decide⟩, out1 := true, next1 := ⟨113, by decide⟩, name := .q 2,
      finalKey := none },
  { out0 := false, next0 := ⟨28, by decide⟩, out1 := true, next1 := ⟨28, by decide⟩, name := .q 20,
      finalKey := none },
  { out0 := false, next0 := ⟨145, by decide⟩, out1 := true, next1 := ⟨145, by decide⟩,
      name := .q 21, finalKey := none },
  { out0 := false, next0 := ⟨124, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 22,
      finalKey := none },
  { out0 := false, next0 := ⟨13, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 23,
      finalKey := none },
  { out0 := false, next0 := ⟨38, by decide⟩, out1 := true, next1 := ⟨104, by decide⟩, name := .q 24,
      finalKey := none },
  { out0 := false, next0 := ⟨49, by decide⟩, out1 := true, next1 := ⟨49, by decide⟩, name := .q 25,
      finalKey := none },
  { out0 := false, next0 := ⟨29, by decide⟩, out1 := true, next1 := ⟨29, by decide⟩, name := .q 26,
      finalKey := none },
  { out0 := false, next0 := ⟨101, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 27,
      finalKey := none },
  { out0 := false, next0 := ⟨98, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 28,
      finalKey := none },
  { out0 := false, next0 := ⟨105, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 29,
      finalKey := none },
  { out0 := false, next0 := ⟨91, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 3,
      finalKey := none },
  { out0 := false, next0 := ⟨100, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 30,
      finalKey := none },
  { out0 := false, next0 := ⟨19, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 31,
      finalKey := none },
  { out0 := false, next0 := ⟨123, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 32,
      finalKey := none },
  { out0 := false, next0 := ⟨83, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 33,
      finalKey := none },
  { out0 := false, next0 := ⟨61, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 34,
      finalKey := none },
  { out0 := false, next0 := ⟨146, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 35,
      finalKey := none },
  { out0 := false, next0 := ⟨45, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 36,
      finalKey := none },
  { out0 := false, next0 := ⟨2, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 37,
      finalKey := none },
  { out0 := false, next0 := ⟨126, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 38,
      finalKey := none },
  { out0 := false, next0 := ⟨14, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 39,
      finalKey := none },
  { out0 := false, next0 := ⟨56, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 4,
      finalKey := none },
  { out0 := false, next0 := ⟨33, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 40,
      finalKey := none },
  { out0 := false, next0 := ⟨18, by decide⟩, out1 := true, next1 := ⟨18, by decide⟩, name := .q 41,
      finalKey := none },
  { out0 := false, next0 := ⟨1, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 42,
      finalKey := none },
  { out0 := false, next0 := ⟨117, by decide⟩, out1 := true, next1 := ⟨157, by decide⟩,
      name := .q 43, finalKey := none },
  { out0 := false, next0 := ⟨108, by decide⟩, out1 := true, next1 := ⟨108, by decide⟩,
      name := .q 44, finalKey := none },
  { out0 := false, next0 := ⟨120, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 45,
      finalKey := none },
  { out0 := false, next0 := ⟨94, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 46,
      finalKey := none },
  { out0 := false, next0 := ⟨128, by decide⟩, out1 := true, next1 := ⟨31, by decide⟩, name := .q 47,
      finalKey := none },
  { out0 := false, next0 := ⟨21, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 48,
      finalKey := none },
  { out0 := false, next0 := ⟨94, by decide⟩, out1 := true, next1 := ⟨43, by decide⟩, name := .q 49,
      finalKey := none },
  { out0 := false, next0 := ⟨78, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 5,
      finalKey := none },
  { out0 := false, next0 := ⟨24, by decide⟩, out1 := true, next1 := ⟨150, by decide⟩, name := .q 50,
      finalKey := none },
  { out0 := false, next0 := ⟨134, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 51,
      finalKey := none },
  { out0 := false, next0 := ⟨93, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 52,
      finalKey := none },
  { out0 := false, next0 := ⟨97, by decide⟩, out1 := true, next1 := ⟨35, by decide⟩, name := .q 53,
      finalKey := none },
  { out0 := false, next0 := ⟨37, by decide⟩, out1 := true, next1 := ⟨108, by decide⟩, name := .q 54,
      finalKey := none },
  { out0 := false, next0 := ⟨12, by decide⟩, out1 := true, next1 := ⟨12, by decide⟩, name := .q 55,
      finalKey := none },
  { out0 := false, next0 := ⟨70, by decide⟩, out1 := true, next1 := ⟨136, by decide⟩, name := .q 56,
      finalKey := none },
  { out0 := false, next0 := ⟨130, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 57,
      finalKey := none },
  { out0 := false, next0 := ⟨22, by decide⟩, out1 := true, next1 := ⟨22, by decide⟩, name := .q 58,
      finalKey := none },
  { out0 := false, next0 := ⟨72, by decide⟩, out1 := true, next1 := ⟨137, by decide⟩, name := .q 59,
      finalKey := none },
  { out0 := false, next0 := ⟨40, by decide⟩, out1 := true, next1 := ⟨51, by decide⟩, name := .q 6,
      finalKey := none },
  { out0 := false, next0 := ⟨74, by decide⟩, out1 := true, next1 := ⟨140, by decide⟩, name := .q 60,
      finalKey := none },
  { out0 := false, next0 := ⟨143, by decide⟩, out1 := true, next1 := ⟨16, by decide⟩, name := .q 61,
      finalKey := none },
  { out0 := false, next0 := ⟨32, by decide⟩, out1 := true, next1 := ⟨66, by decide⟩, name := .q 62,
      finalKey := none },
  { out0 := false, next0 := ⟨95, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 63,
      finalKey := none },
  { out0 := false, next0 := ⟨11, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 64,
      finalKey := none },
  { out0 := false, next0 := ⟨116, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 65,
      finalKey := none },
  { out0 := false, next0 := ⟨156, by decide⟩, out1 := true, next1 := ⟨41, by decide⟩, name := .q 66,
      finalKey := none },
  { out0 := false, next0 := ⟨142, by decide⟩, out1 := true, next1 := ⟨142, by decide⟩,
      name := .q 67, finalKey := none }
]

@[simp] theorem rows1_size : rows1.size = 64 := by simp [rows1]

def rows2 : Array Row := #[
  { out0 := false, next0 := ⟨88, by decide⟩, out1 := true, next1 := ⟨88, by decide⟩, name := .q 68,
      finalKey := none },
  { out0 := false, next0 := ⟨39, by decide⟩, out1 := true, next1 := ⟨5, by decide⟩, name := .q 69,
      finalKey := none },
  { out0 := false, next0 := ⟨154, by decide⟩, out1 := true, next1 := ⟨104, by decide⟩, name := .q 7,
      finalKey := none },
  { out0 := false, next0 := ⟨153, by decide⟩, out1 := true, next1 := ⟨153, by decide⟩,
      name := .q 70, finalKey := none },
  { out0 := false, next0 := ⟨64, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 71,
      finalKey := none },
  { out0 := false, next0 := ⟨90, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 72,
      finalKey := none },
  { out0 := false, next0 := ⟨151, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 73,
      finalKey := none },
  { out0 := false, next0 := ⟨6, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 74,
      finalKey := none },
  { out0 := false, next0 := ⟨44, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 75,
      finalKey := none },
  { out0 := false, next0 := ⟨46, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 76,
      finalKey := none },
  { out0 := false, next0 := ⟨139, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 77,
      finalKey := none },
  { out0 := false, next0 := ⟨103, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 78,
      finalKey := none },
  { out0 := false, next0 := ⟨50, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 79,
      finalKey := none },
  { out0 := false, next0 := ⟨17, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 8,
      finalKey := none },
  { out0 := false, next0 := ⟨68, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 82,
      finalKey := none },
  { out0 := false, next0 := ⟨50, by decide⟩, out1 := true, next1 := ⟨50, by decide⟩, name := .q 83,
      finalKey := none },
  { out0 := false, next0 := ⟨82, by decide⟩, out1 := true, next1 := ⟨10, by decide⟩, name := .q 84,
      finalKey := none },
  { out0 := false, next0 := ⟨152, by decide⟩, out1 := true, next1 := ⟨4, by decide⟩, name := .q 85,
      finalKey := none },
  { out0 := false, next0 := ⟨112, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 86,
      finalKey := none },
  { out0 := false, next0 := ⟨9, by decide⟩, out1 := true, next1 := ⟨7, by decide⟩, name := .q 87,
      finalKey := none },
  { out0 := false, next0 := ⟨80, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 88,
      finalKey := none },
  { out0 := false, next0 := ⟨73, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 89,
      finalKey := none },
  { out0 := false, next0 := ⟨20, by decide⟩, out1 := true, next1 := ⟨63, by decide⟩, name := .q 9,
      finalKey := none },
  { out0 := false, next0 := ⟨115, by decide⟩, out1 := true, next1 := ⟨56, by decide⟩, name := .q 90,
      finalKey := none },
  { out0 := false, next0 := ⟨109, by decide⟩, out1 := true, next1 := ⟨25, by decide⟩, name := .q 91,
      finalKey := none },
  { out0 := false, next0 := ⟨129, by decide⟩, out1 := true, next1 := ⟨2, by decide⟩, name := .q 92,
      finalKey := none },
  { out0 := false, next0 := ⟨106, by decide⟩, out1 := true, next1 := ⟨106, by decide⟩,
      name := .q 93, finalKey := none },
  { out0 := false, next0 := ⟨47, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 94,
      finalKey := none },
  { out0 := false, next0 := ⟨73, by decide⟩, out1 := true, next1 := ⟨73, by decide⟩, name := .q 95,
      finalKey := none },
  { out0 := false, next0 := ⟨108, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 96,
      finalKey := none },
  { out0 := false, next0 := ⟨85, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 97,
      finalKey := none },
  { out0 := false, next0 := ⟨148, by decide⟩, out1 := true, next1 := ⟨97, by decide⟩, name := .q 98,
      finalKey := none },
  { out0 := false, next0 := ⟨37, by decide⟩, out1 := true, next1 := ⟨94, by decide⟩, name := .q 99,
      finalKey := none }
]

@[simp] theorem rows2_size : rows2.size = 33 := by simp [rows2]

/-- Total lookup into the three bounded row chunks. -/
def row (s : State) : Row :=
  if h0 : s.val < 64 then
    rows0[s.val]'(by rw [rows0_size]; omega)
  else if h1 : s.val < 128 then
    rows1[s.val - 64]'(by rw [rows1_size]; omega)
  else
    rows2[s.val - 128]'(by rw [rows2_size]; omega)

/-- The written bit for one semantic LIFT_1 transition. -/
def written (s : State) (read : Bool) : Bool :=
  if read then (row s).out1 else (row s).out0

/-- The next semantic control state after reading one bit. -/
def step (s : State) (read : Bool) : State :=
  if read then (row s).next1 else (row s).next0

def stateName (s : State) : StateName := (row s).name

def finalKey (s : State) : Option FinalKey := (row s).finalKey

def renderFinalKey : FinalKey → String
  | .D => "LFT1D"
  | .T => "LFT1T"
  | .dormantBad => "dormant-bad"

def renderStateName : StateName → String
  | .q n => "LFT1.q" ++ toString n
  | .header => "LFT1.H"
  | .final key => "LFT1.END." ++ renderFinalKey key

def sourceStateName (s : State) : String := renderStateName (stateName s)

/-- The source's sole header is index three after lexical minimizer sorting. -/
def initial : State := ⟨3, by decide⟩

end Tile.Construction.Passes.Lift.Lft1Control


