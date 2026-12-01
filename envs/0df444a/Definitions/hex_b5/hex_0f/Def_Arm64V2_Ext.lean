-- Prove2me | Definitions.hex_b5.hex_0f.Def_Arm64V2_Ext
-- name    : Arm64V2_Ext
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T22:14:18.134673+00:00
-- url     : https://prove2.me/theorems/b50fb0cf-3314-5017-b862-e77330173b69
-- title:
--   Arm64 semantics v2 — Arm64.V2.Ext: instruction-set extensions
-- statement:
--   Part of semantics v2 of the AArch64 Linux user-process model on prove2.me: the CPU as a parameter (what Linux reports to a process: `AT_HWCAP`, `AT_HWCAP2`, the emulated `MIDR_EL1`), four further instruction groups, and `SIGILL` for an instruction whose capability bit the CPU does not report. New for prove2.me, not part of google-deepmind/code-verification; it extends DeepMind's `Arm64.Trusted` (the `Def_Arm64_*` bundles) without changing it. Source: [Def_Arm64V2_Ext.lean](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/Definitions/Def_Arm64V2_Ext.lean); design and the checks behind it (differential tests against qemu-user and Unicorn, capability tables against LLVM and QEMU): the repository's [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/README.md) and [DESIGN-v2.md](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/DESIGN-v2.md).
-- source:
--   dbenbenn/arm64-semantics-p2m, semantics v2 (new for prove2.me; extends google-deepmind/code-verification Arm64.Trusted, Apache License 2.0), https://github.com/dbenbenn/arm64-semantics-p2m/blob/main/Definitions/Def_Arm64V2_Ext.lean

/-
New for prove2.me (semantics v2); not part of upstream google-deepmind/code-verification.
Licensed under the Apache License, Version 2.0, like the rest of this repository.
-/

module

public import Definitions.hex_34.hex_c5.Def_Arm64V2_Cpu

/-!
# `Arm64.V2.Ext`: instruction-set extensions

An extension gives meaning to instruction words that v1's `Arm64.decode` rejects. v2's fetch
tries v1's decoder first and the extension's only when v1's returns `none`. So an extension
can never change what a v1-decodable word does, except through CPU-feature gating
(`Arm64.V2.baseReqs`) and the emulated `MIDR_EL1` read.

v2 itself is one extension (`Arm64.V2.isa`, the four instruction groups agreed 2026-11-30). A later
version adds a new extension with `Ext.append`. `Ext.Extends` says one extension decodes at least
the words another decodes, with the same meaning; the judgments of `Def_Arm64V2_Hoare` are
monotone along it.
-/

@[expose] public section

namespace Arm64.V2

/-- An instruction-set extension. -/
structure Ext where
  /-- Syntax of the extension's instructions. -/
  Instr : Type
  /-- Partial decoder. It is consulted only for words `Arm64.decode` rejects. -/
  decode : BitVec 32 → Option Instr
  /-- The capability bits an instruction needs; with one of them clear it is UNDEFINED. -/
  reqs : Instr → List HwcapBit
  /-- Execution of one instruction (including the `pc` advance), on a CPU that has `reqs`. It does
  not depend on the CPU otherwise. -/
  exec : Instr → State → State

/-- The empty extension: v2 with it decodes exactly what v1 decodes. -/
def Ext.empty : Ext where
  Instr := Empty
  decode _ := none
  reqs i := nomatch i
  exec i := nomatch i

/-- `E₁` then `E₂`: a word goes to `E₂` only when `E₁` rejects it. -/
def Ext.append (E₁ E₂ : Ext) : Ext where
  Instr := E₁.Instr ⊕ E₂.Instr
  decode w :=
    match E₁.decode w with
    | some i => some (.inl i)
    | none => (E₂.decode w).map .inr
  reqs
    | .inl i => E₁.reqs i
    | .inr i => E₂.reqs i
  exec
    | .inl i => E₁.exec i
    | .inr i => E₂.exec i

/-- `E'` decodes every word `E` decodes, needing the same capability bits and executing the same
way. -/
def Ext.Extends (E E' : Ext) : Prop :=
  ∀ w i, E.decode w = some i →
    ∃ i', E'.decode w = some i' ∧ E'.reqs i' = E.reqs i ∧ E'.exec i' = E.exec i

end Arm64.V2


