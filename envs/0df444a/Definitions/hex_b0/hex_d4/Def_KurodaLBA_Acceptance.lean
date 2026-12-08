-- Prove2me | Definitions.hex_b0.hex_d4.Def_KurodaLBA_Acceptance
-- name    : KurodaLBA_Acceptance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:12.954244+00:00
-- url     : https://prove2.me/theorems/b0d4dfcc-0661-5362-82c4-fa84f1701038
-- title:
--   Absolute and relative acceptance and rejection of a language by linear-bounded automata
-- statement:
--   Let $L\subseteq V_1^*$ for a finite alphabet $V_1$ (the type `α`). An automaton $M$ whose vocabulary $V$ contains $V_1$ (through an injection $\iota:V_1\to V$) **accepts $L$ (absolutely)** if the language accepted by $M$ is exactly the copy $\{\iota(w): w\in L\}$ of $L$; **rejects $L$ (absolutely)** likewise with the rejected language. $L$ is **accepted relative to the input alphabet $V_1$** if, for every $w\in V_1^*$, $M$ accepts $\iota(w)$ just when $w\in L$ (p. 219); relative rejection likewise.
--
--   `LBAAccepts L` (`DLBAAccepts L`): some (deterministic) linear-bounded automaton over some finite vocabulary containing $V_1$ accepts $L$ absolutely; `LBARejects`, `DLBARejects` likewise for rejection.
-- source:
--   Kuroda, Inform. Control 7 (1964), p. 208-209 and Section 2, p. 219

import Mathlib
import Definitions.hex_1d.hex_43.Def_KurodaLBA_LBA

/-!
Acceptance of a language over an input alphabet by a linear-bounded automaton — Kuroda,
Inform. Control 7 (1964), p. 208-209 (absolute) and p. 219 (relative to an input alphabet).

A language `L ⊆ V₁*` is fed to an automaton whose tape vocabulary `Γ` contains `V₁`; the
inclusion `V₁ ⊆ Γ` is an injection `ι : α → Γ`.
-/

namespace KurodaLBA

variable {α Γ : Type}

/-- The copy `{ι(w) | w ∈ L} ⊆ Γ*` of a language `L ⊆ α*` under the alphabet inclusion `ι`. -/
def embedLang (ι : α → Γ) (L : Language α) : Language Γ :=
  {u | ∃ w ∈ L, u = w.map ι}

/-- `L ⊆ α*` is accepted (absolutely) by some linear-bounded automaton: for some finite tape
vocabulary `Γ ⊇ α` the automaton accepts exactly the strings of `L` (p. 208-209). -/
def LBAAccepts (L : Language α) : Prop :=
  ∃ (Γ : Type) (_ : Fintype Γ) (ι : α → Γ), Function.Injective ι ∧
    ∃ M : LBA Γ, M.accepted = embedLang ι L

/-- `L ⊆ α*` is accepted (absolutely) by some deterministic linear-bounded automaton. -/
def DLBAAccepts (L : Language α) : Prop :=
  ∃ (Γ : Type) (_ : Fintype Γ) (ι : α → Γ), Function.Injective ι ∧
    ∃ M : LBA Γ, M.Deterministic ∧ M.accepted = embedLang ι L

/-- `L ⊆ α*` is rejected (absolutely) by some linear-bounded automaton: the language rejected
by the automaton is exactly the copy of `L`. -/
def LBARejects (L : Language α) : Prop :=
  ∃ (Γ : Type) (_ : Fintype Γ) (ι : α → Γ), Function.Injective ι ∧
    ∃ M : LBA Γ, M.rejected = embedLang ι L

/-- `L ⊆ α*` is rejected (absolutely) by some deterministic linear-bounded automaton. -/
def DLBARejects (L : Language α) : Prop :=
  ∃ (Γ : Type) (_ : Fintype Γ) (ι : α → Γ), Function.Injective ι ∧
    ∃ M : LBA Γ, M.Deterministic ∧ M.rejected = embedLang ι L

/-- Acceptance relative to the input alphabet `α` (p. 219): a string over `α` is accepted by
`M` just when it is in `L`. -/
def LBA.AcceptsRel (M : LBA Γ) (ι : α → Γ) (L : Language α) : Prop :=
  ∀ w : List α, w.map ι ∈ M.accepted ↔ w ∈ L

/-- Rejection relative to the input alphabet `α` (p. 219): a string over `α` is rejected by
`M` just when it is in `L`. -/
def LBA.RejectsRel (M : LBA Γ) (ι : α → Γ) (L : Language α) : Prop :=
  ∀ w : List α, w.map ι ∈ M.rejected ↔ w ∈ L

end KurodaLBA


