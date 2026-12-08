-- Prove2me | Definitions.hex_eb.hex_d5.Def_KurodaLBA_StronglyRepresentable
-- name    : KurodaLBA_StronglyRepresentable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:43.146736+00:00
-- url     : https://prove2.me/theorems/ebd571ed-487a-5bb5-9884-ad00b922e862
-- title:
--   Strong representability (Myhill)
-- statement:
--   A deterministic linear-bounded automaton $M$ **strongly represents** $L$ if $M$ accepts $L$ and $L(M,L,\Sigma)=L(M,\omega)=\emptyset$ (no computation leaves the left end, none runs forever). $L$ is **strongly representable** if some deterministic linear-bounded automaton strongly represents it.
-- source:
--   Kuroda, Inform. Control 7 (1964), Section 2, p. 220

import Mathlib
import Definitions.hex_6d.hex_cd.Def_KurodaLBA_ExitLang
import Definitions.hex_b0.hex_d4.Def_KurodaLBA_Acceptance

/-!
Strong representability (Myhill), as restated in Kuroda, Inform. Control 7 (1964), p. 220.
-/

namespace KurodaLBA

variable {α Γ : Type}

/-- `M` strongly represents `L` (p. 220): `M` is deterministic, accepts `L`, and
`L(M, L, Σ) = L(M, ω) = ∅`. -/
def LBA.StronglyRepresents (M : LBA Γ) (ι : α → Γ) (L : Language α) : Prop :=
  M.Deterministic ∧ M.accepted = embedLang ι L ∧
    (∀ x : List Γ, x ∉ M.exitLang .L Set.univ) ∧ ∀ x : List Γ, x ∉ M.omegaLang

/-- `L ⊆ α*` is strongly representable: some deterministic linear-bounded automaton over a finite
tape vocabulary `Γ ⊇ α` strongly represents it. -/
def IsStronglyRepresentable (L : Language α) : Prop :=
  ∃ (Γ : Type) (_ : Fintype Γ) (ι : α → Γ), Function.Injective ι ∧
    ∃ M : LBA Γ, M.StronglyRepresents ι L

end KurodaLBA


