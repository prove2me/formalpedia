-- Prove2me | Definitions.hex_2d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10ProductRuleSymmetric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10ProductRuleSymmetric
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:50:38.083093+00:00
-- url     : https://prove2.me/theorems/2d951bfa-8041-48be-bd3e-b7d7ceef4dfd
-- title:
--   D10 Product Rule Symmetric
-- statement:
--   Definitions and structural lemmas for D10 Product Rule Symmetric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10ProductRuleSymmetric.lean

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
namespace GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq
def contrL {m : ℕ} (i : Fin m) : Ext m →ₗ[ℂ] Ext m where
  toFun := contr i
  map_add' := contr_add i
  map_smul' := contr_smul i
def adjL {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (a : Fin g) : Ext (0 + 0 + g) →ₗ[ℂ] Ext (0 + 0 + g) :=
  -∑ c, G a c • contrL (dzb 0 c)
end GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq


