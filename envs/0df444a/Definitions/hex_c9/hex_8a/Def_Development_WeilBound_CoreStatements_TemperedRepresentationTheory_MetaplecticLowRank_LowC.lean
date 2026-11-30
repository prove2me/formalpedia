-- Prove2me | Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:37:01.503511+00:00
-- url     : https://prove2.me/theorems/c98a64fa-a9e2-538d-9af0-2cf016554c5f
-- title:
--   Low C
-- statement:
--   Definitions and structural lemmas for Low C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MetaplecticLowRank/LowC.lean

import Mathlib
import Definitions.hex_e7.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__MoyPrasadJacquetIsoTrivial_8a2e65f5b74627b5
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.LowerBoundConstant
open GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead
abbrev Gx (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n s : ℕ} {d : Fin s → ℕ}
    (e : (Σ a, Fin (d a)) ≃ Fin n) : Subgroup (GL (Fin n) k) :=
  KOne k (Fin n) ⊔ (unipRad k e ⊓ KO k (Fin n))
def lowC (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n s : ℕ} {d : Fin s → ℕ}
    (e : (Σ a, Fin (d a)) ≃ Fin n) : Set (GL (Fin n) k) :=
  {c | c ∈ KOne k (Fin n) ∧
    ∀ i j : Fin n, ¬ (e.symm j).1 < (e.symm i).1 → ((c : Matrix (Fin n) (Fin n) k) - 1) i j = 0}
end PositivityTheory.LowerBoundConstant
end


