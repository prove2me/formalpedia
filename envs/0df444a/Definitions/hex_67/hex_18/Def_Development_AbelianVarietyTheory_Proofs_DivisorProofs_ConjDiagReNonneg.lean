-- Prove2me | Definitions.hex_67.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjDiagReNonneg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjDiagReNonneg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:22:30.584416+00:00
-- url     : https://prove2.me/theorems/6718b3e8-3583-55ea-806f-30605a1d79d3
-- title:
--   Conj Diag Re Nonneg
-- statement:
--   Definitions and structural lemmas for Conj Diag Re Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjDiagReNonneg.lean

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PsCo.Pc1
open scoped ComplexConjugate
namespace GlobalTheory.PsCo.Pc3
variable {n : ℕ}
def prP (ε : Fin n → Bool) : Mat n := diagonal fun i => if ε i then 1 else 0
def sgM (ε : Fin n → Bool) : Mat n := diagonal fun i => if ε i then 1 else -1
def bExt (ε : Fin n → Bool) (B : Mode ε → ℂ) (p : Fin n × Fin n) : ℂ :=
  if h : ε p.1 = true ∧ ε p.2 = false then B ⟨p, h⟩ else 0
end GlobalTheory.PsCo.Pc3


