-- Prove2me | Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
-- name    : Lean4_unit_interval_aux
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:07:31.986854+00:00
-- url     : https://prove2.me/theorems/5dcef81a-1003-519f-878c-a010e3a54125
-- title:
--   unit interval aux
-- statement:
--   Definitions and structural lemmas for unit interval aux, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/unit_interval_aux.lean

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
set_option autoImplicit true
open scoped unitInterval
namespace unitIAux
section
noncomputable section
lemma half_mem_I : (2⁻¹ : ℝ) ∈ I :=
⟨by norm_num, by norm_num⟩
abbrev half_I : I := ⟨(2⁻¹ : ℝ), half_mem_I⟩
end
end
end unitIAux


