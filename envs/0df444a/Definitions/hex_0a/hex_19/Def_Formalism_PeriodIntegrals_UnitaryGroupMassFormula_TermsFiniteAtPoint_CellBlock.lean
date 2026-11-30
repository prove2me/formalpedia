-- Prove2me | Definitions.hex_0a.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBlock
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBlock
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:04:27.839214+00:00
-- url     : https://prove2.me/theorems/0a193aeb-64a1-495d-96d1-cfd7896a63e0
-- title:
--   Cell Block
-- statement:
--   Definitions and structural lemmas for Cell Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellBlock.lean

import Mathlib
import Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace PI.TermsAtPtFiniteW.CellW
open NumberField Formalism.MainNotions.S Matrix
variable {E : Type} [Field E] [NumberField E]
def revJ (K : Type*) [Zero K] [One K] (s : ℕ) : Matrix (Fin s) (Fin s) K :=
  fun i j => if j = Fin.rev i then 1 else 0
section Rev
variable {K : Type*} [Field K] {s : ℕ}
end Rev
section Blocks
variable {K : Type*} {s n : ℕ}
variable [CommRing K]
end Blocks
def BDm {N : ℕ} (W : Matrix (Fin N) (Fin N) E) : Prop :=
  ∀ d : 𝓞 E, d ≠ 0 → ∃ D : 𝓞 E, D ≠ 0 ∧ ∀ Z : Matrix (Fin N) (Fin N) E, Intg d Z →
    (∃ L0 U0, IsLoUni L0 ∧ IsUpUni U0 ∧ Z = L0 * W * U0) →
    ∃ L1 U1, IsLoUni L1 ∧ IsUpUni U1 ∧ Z = L1 * W * U1 ∧ Intg D L1 ∧ Intg D U1
end PI.TermsAtPtFiniteW.CellW


