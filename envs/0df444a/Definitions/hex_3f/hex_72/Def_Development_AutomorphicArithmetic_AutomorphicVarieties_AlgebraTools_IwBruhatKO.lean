-- Prove2me | Definitions.hex_3f.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwBruhatKO
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwBruhatKO
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:03:06.354898+00:00
-- url     : https://prove2.me/theorems/3f722908-23c1-42d6-95cd-d0e4b12afcc7
-- title:
--   Iw Bruhat KO
-- statement:
--   Definitions and structural lemmas for Iw Bruhat KO, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwBruhatKO.lean

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools.BruhatKO
open DoubleCoset
variable {n : ℕ} {k : Type} [Field k]
def RowsReduced (M : Matrix (Fin n) (Fin n) k) (t : ℕ) : Prop :=
  ∃ p : Fin n → Fin n, ∀ i : Fin n, t ≤ i.val →
    M i (p i) ≠ 0 ∧ (∀ c, c ≠ p i → M i c = 0) ∧ (∀ r, r ≠ i → M r (p i) = 0)
end UpperTheory.V.AlgebraTools.BruhatKO


