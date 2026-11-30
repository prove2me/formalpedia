-- Prove2me | Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
-- name    : Nikodym_LowerBound_Hilbert_Normalized
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:50:06.735464+00:00
-- url     : https://prove2.me/theorems/1fa4a807-6946-54c3-8f45-182956567bf2
-- title:
--   Normalized
-- statement:
--   Definitions and structural lemmas for Normalized, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Normalized.lean

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
namespace Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
noncomputable def cum (S : Set (Fin d → ℕ)) (t : ℕ) : ℕ :=
  ∑ s ∈ range (t + 1), layerCard S s
def lift (S : Set (Fin d → ℕ)) : Set (Fin (d + 1) → ℕ) :=
  {β | Fin.init β ∈ S}
end Nikodym.LowerBound


