-- Prove2me | Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:01:18.9962+00:00
-- url     : https://prove2.me/theorems/f1d2ca47-1ac8-459e-acf4-20834c659139
-- title:
--   Block Anti
-- statement:
--   Definitions and structural lemmas for Block Anti, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/BlockAnti.lean

import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
def Gap3 (ε : Fin n → Bool) (lam : Fin n → ℝ) : Prop :=
  StrictAnti lam ∧ ∃ h : ℝ, GapAtLeast ε lam h ∧ (n : ℝ) - 1 < h
def BlockAnti (ε : Fin n → Bool) (lam : Fin n → ℝ) : Prop :=
  ∀ a b : Fin n, a < b → ε a = ε b → 1 ≤ lam a - lam b
def IsPosNC (ε : Fin n → Bool) (Ph : Finset (Fin n × Fin n)) : Prop :=
  ∀ x ∈ Ph, x.1 < x.2 ∧ ε x.1 ≠ ε x.2
def phSum (Ph : Finset (Fin n × Fin n)) : Fin n → ℝ := ∑ x ∈ Ph, root x.1 x.2
end ReciprocityTheory.ChartRestriction.DS.TRGap


