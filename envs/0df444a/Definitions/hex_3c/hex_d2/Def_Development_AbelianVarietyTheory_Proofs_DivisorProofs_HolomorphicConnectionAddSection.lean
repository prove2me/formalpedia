-- Prove2me | Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:32:56.518272+00:00
-- url     : https://prove2.me/theorems/3cd236d9-0bdf-4ce1-9cd8-38b9ced69c2c
-- title:
--   Holomorphic Connection Add Section
-- statement:
--   Definitions and structural lemmas for Holomorphic Connection Add Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicConnectionAddSection.lean

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
namespace GlobalTheory.TorsionForm
theorem wedge_add {m : ℕ} (i : Fin m) (w w' : Ext m) : wedge i (w + w') = wedge i w + wedge i w' := by
  funext S; simp only [wedge, Pi.add_apply]; split_ifs <;> ring
theorem wedge_smul {m : ℕ} (i : Fin m) (c : ℂ) (w : Ext m) : wedge i (c • w) = c • wedge i w := by
  funext S; simp only [wedge, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
theorem contr_add {m : ℕ} (i : Fin m) (w w' : Ext m) : contr i (w + w') = contr i w + contr i w' := by
  funext S; simp only [contr, Pi.add_apply]; split_ifs <;> ring
theorem contr_smul {m : ℕ} (i : Fin m) (c : ℂ) (w : Ext m) : contr i (c • w) = c • contr i w := by
  funext S; simp only [contr, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
def wedgeL {m : ℕ} (i : Fin m) : Ext m →L[ℂ] Ext m :=
  LinearMap.toContinuousLinearMap
    { toFun := wedge i, map_add' := wedge_add i, map_smul' := wedge_smul i }
def contrL {m : ℕ} (i : Fin m) : Ext m →L[ℂ] Ext m :=
  LinearMap.toContinuousLinearMap
    { toFun := contr i, map_add' := contr_add i, map_smul' := contr_smul i }
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
def baseD (β : Fin n → E) (φ : E → ℂ) (b : E) (w : Ext (n + n + g)) : Ext (n + n + g) :=
  ∑ i, (wedge (dt g i) (d10 φ b (β i) • w) + wedge (dtb g i) (d01 φ b (β i) • w))
section Add
variable {m : ℕ} {s₁ s₂ : Pt E g → Ext m} {P : Pt E g}
end Add
section Add2
variable {s₁ s₂ : Pt E g → Ext (n + n + g)} {P : Pt E g}
end Add2
end GlobalTheory.TorsionForm


