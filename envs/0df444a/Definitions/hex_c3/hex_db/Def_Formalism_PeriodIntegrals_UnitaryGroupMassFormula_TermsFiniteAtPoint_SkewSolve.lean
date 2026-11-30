-- Prove2me | Definitions.hex_c3.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_SkewSolve
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_SkewSolve
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:50:58.539158+00:00
-- url     : https://prove2.me/theorems/c3db09d9-a448-5a2a-9cd0-32b9a332fe4b
-- title:
--   Skew Solve
-- statement:
--   Definitions and structural lemmas for Skew Solve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/SkewSolve.lean

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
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
namespace PI.TermsAtPtFiniteW
open Formalism.MainNotions.S
def RowsDep : Prop :=
  ∀ (E : Type) [Field E] (r : ℕ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (u : Fin r → E), u ≠ 0 →
    (∀ b, ∑ c, u c * Z (Fin.castSucc c) b = 0) → leadMinorE Z (r + 1) = 0 ∧ leadMinorE Z r = 0
def RightInv : Prop :=
  ∀ (E : Type) [Field E] (r : ℕ) (β : Matrix (Fin r) (Fin (r + 1)) E),
    (∀ u : Fin r → E, (∀ b, ∑ c, u c * β c b = 0) → u = 0) →
    ∃ (Q : Matrix (Fin (r + 1)) (Fin r) E) (v l : Fin (r + 1) → E),
      β * Q = 1 ∧ (∀ c, ∑ b, β c b * v b = 0) ∧ ∀ i j, (Q * β) i j = (if i = j then 1 else 0) - v i * l j
def SkewSolve : Prop :=
  ∀ (E : Type) [Field E] [StarRing E] (r : ℕ) (β x : Matrix (Fin r) (Fin (r + 1)) E)
    (Q : Matrix (Fin (r + 1)) (Fin r) E) (v l : Fin (r + 1) → E),
    (∀ u : Fin r → E, (∀ b, ∑ c, u c * β c b = 0) → u = 0) →
    β * Q = 1 → (∀ c, ∑ b, β c b * v b = 0) → (∀ i j, (Q * β) i j = (if i = j then 1 else 0) - v i * l j) →
    (∀ a b, ∑ c, (star (β c a) * x c b + star (x c a) * β c b) = 0) →
      (∀ c d, (x * Q) c d + star ((x * Q) d c) = 0) ∧ x = (x * Q) * β
end PI.TermsAtPtFiniteW


