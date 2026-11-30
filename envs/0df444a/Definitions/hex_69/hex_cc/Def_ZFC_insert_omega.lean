-- Prove2me | Definitions.hex_69.hex_cc.Def_ZFC_insert_omega
-- name    : ZFC_insert_omega
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:07:52.507066+00:00
-- url     : https://prove2.me/theorems/69cc480d-f8f7-559c-9079-b37d9a09ac18
-- title:
--   Insertion, singletons, pairs and the von Neumann ordinal `ZFC.omega`
-- statement:
--   Defines **insertion** $\mathrm{insert}\ x\ y = \{x\} \cup y$ (as a `Quotient.map₂` of pre-set insertion, with a hand-built respect proof), the `Singleton` instance (so `{x}` and `{y, z}` notations work), and the **first infinite von Neumann ordinal** `omega`, the set that witnesses the Axiom of Infinity in the model.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean

import Definitions.hex_67.hex_81.Def_ZFC_core

/-!
# Insertion, singletons, pairs and the von Neumann ordinal `ZFC.omega`

Transplanted verbatim from `Mathlib/SetTheory/ZFC/Basic.lean`
(mathlib4, commit 2dc7c52a612156bc7b283c0c429483a9529a5d29), with every declaration placed in the mission
namespace `ZFC` (Mathlib's own `ZFSet` namespace is deliberately not imported
by mission files).
-/

universe u

namespace ZFC

/-- `Insert x y` is the set `{x} ∪ y` -/
protected def Insert : ZFC → ZFC → ZFC :=
  Quotient.map₂ PSet.insert
    fun _ _ uv ⟨_, _⟩ ⟨_, _⟩ ⟨αβ, βα⟩ =>
      ⟨fun o =>
        match o with
        | some a =>
          let ⟨b, hb⟩ := αβ a
          ⟨some b, hb⟩
        | none => ⟨none, uv⟩,
        fun o =>
        match o with
        | some b =>
          let ⟨a, ha⟩ := βα b
          ⟨some a, ha⟩
        | none => ⟨none, uv⟩⟩

instance : Insert ZFC ZFC :=
  ⟨ZFC.Insert⟩

instance : Singleton ZFC ZFC :=
  ⟨fun x => insert x ∅⟩

instance : LawfulSingleton ZFC ZFC :=
  ⟨fun _ => rfl⟩

/-- `omega` is the first infinite von Neumann ordinal -/
def omega : ZFC :=
  mk PSet.omega

end ZFC


