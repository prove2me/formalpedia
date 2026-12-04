-- Prove2me | Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPartialTraceGeometricLe
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPartialTraceGeometricLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:06:27.404347+00:00
-- url     : https://prove2.me/theorems/b5d309ce-8e1e-5b07-895a-24d62996e63d
-- title:
--   Norm Inertia Partial Trace Geometric Le
-- statement:
--   Definitions and structural lemmas for Norm Inertia Partial Trace Geometric Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormInertiaPartialTraceGeometricLe.lean

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPowPrimePowSubLeStatement
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGeomSumGaloisLeStatement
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
namespace GlobalTheory.PartialTraceGain
def fixedAdd {l : ℕ} [Fact l.Prime] (H : Subgroup (GQ l)) : AddSubgroup (Om l) where
  carrier := {x | ∀ g ∈ H, g x = x}
  add_mem' := fun {a b} ha hb g hg => by rw [map_add, ha g hg, hb g hg]
  zero_mem' := fun g _ => map_zero g
  neg_mem' := fun {a} ha g hg => by rw [map_neg, ha g hg]
end GlobalTheory.PartialTraceGain


