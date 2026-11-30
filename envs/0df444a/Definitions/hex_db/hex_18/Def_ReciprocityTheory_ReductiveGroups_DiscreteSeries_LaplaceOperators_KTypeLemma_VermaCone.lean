-- Prove2me | Definitions.hex_db.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaCone
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaCone
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:03:52.90406+00:00
-- url     : https://prove2.me/theorems/db187948-717f-4a7d-9cb0-0ab02b6e48cc
-- title:
--   Verma Cone
-- statement:
--   Definitions and structural lemmas for Verma Cone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaCone.lean

import Definitions.hex_53.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeC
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
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
section Inst3
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
def vcSgl (φ : M) : Fin n → Fin n → M := fun t => Pi.single t φ
def vcRV (n : ℕ) : Fin n → ℕ := fun t => (t : ℕ)
def vcRVd (n : ℕ) : Fin n → ℕ := fun t => (Fin.rev t : ℕ)
def vcThV (lam : Fin n → ℝ) : ℕ → ℂ := fun k => if h : k < n then ((thV lam ⟨k, h⟩ : ℝ) : ℂ) else 0
def vcThVd (lam : Fin n → ℝ) : ℕ → ℂ :=
  fun k => if h : k < n then ((thVd lam (Fin.rev ⟨k, h⟩) : ℝ) : ℂ) else 0
end Inst3
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK


