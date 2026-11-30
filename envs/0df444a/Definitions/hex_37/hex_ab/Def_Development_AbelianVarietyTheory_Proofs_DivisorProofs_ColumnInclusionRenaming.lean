-- Prove2me | Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:19:38.94219+00:00
-- url     : https://prove2.me/theorems/37ab7d02-ffef-5261-8c28-0f0dabf5feac
-- title:
--   Column Inclusion Renaming
-- statement:
--   Definitions and structural lemmas for Column Inclusion Renaming, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnInclusionRenaming.lean

import Mathlib
import Definitions.hex_1b.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceSubstitution
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ExtensionSingularValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.L2.DIV
noncomputable section
namespace GlobalTheory.Proof.ColumnInclusionRenaming
open GlobalTheory.IndefiniteRowSideFullHecke
def colIncl {n₀ n₁ : ℕ} (h : n₀ ≤ n₁) (r : ℕ) : Fin r × Fin n₀ → Fin r × Fin n₁ :=
  fun v => (v.1, Fin.castLE h v.2)
end GlobalTheory.Proof.ColumnInclusionRenaming


