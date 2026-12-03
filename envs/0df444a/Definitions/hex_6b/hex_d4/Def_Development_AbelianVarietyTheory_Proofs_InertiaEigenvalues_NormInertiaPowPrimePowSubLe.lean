-- Prove2me | Definitions.hex_6b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPowPrimePowSubLe
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPowPrimePowSubLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T09:06:28.873151+00:00
-- url     : https://prove2.me/theorems/6bd484ab-c29d-55fd-9968-45528f88ac5f
-- title:
--   Norm Inertia Pow Prime Pow Sub Le
-- statement:
--   Definitions and structural lemmas for Norm Inertia Pow Prime Pow Sub Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormInertiaPowPrimePowSubLe.lean

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_87.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGeomSumGaloisLe
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowIndexLeOfFixed
import Definitions.hex_8b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
namespace GlobalTheory.InertiaMove
def fixedAdd {l : ℕ} [Fact l.Prime] (H : Subgroup (GQ l)) : AddSubgroup (Om l) where
  carrier := {x | ∀ g ∈ H, g x = x}
  add_mem' := fun {a b} ha hb g hg => by rw [map_add, ha g hg, hb g hg]
  zero_mem' := fun g _ => map_zero g
  neg_mem' := fun {a} ha g hg => by rw [map_neg, ha g hg]
end GlobalTheory.InertiaMove


