-- Prove2me | Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:24:30.930783+00:00
-- url     : https://prove2.me/theorems/007de1de-0eed-5540-bdcc-140cdf42eaf5
-- title:
--   Completed Lattice Stabilizer Compact Open
-- statement:
--   Definitions and structural lemmas for Completed Lattice Stabilizer Compact Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompletedLatticeStabilizerCompactOpen.lean

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct Topology
namespace GlobalTheory.Mem.Vol.StabGroup
noncomputable def stabGrp (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (L : Set (Fin M → E)) :
    Subgroup (HA (Af F) σ J) where
  carrier := {h | StabHat F L (HA.mat (Af F) σ J h).1}
  one_mem' := fun y => by
    change _ ↔ (1 : Matrix (Fin M) (Fin M) (Af F ⊗[F] E)).mulVec y ∈ _
    rw [Matrix.one_mulVec]
  mul_mem' := by
    intro a b ha hb y
    change _ ↔ ((HA.mat (Af F) σ J a).1 * (HA.mat (Af F) σ J b).1).mulVec y ∈ _
    rw [← Matrix.mulVec_mulVec]
    exact (hb y).trans (ha _)
  inv_mem' := by
    intro a ha y
    change _ ↔ ((HA.mat (Af F) σ J a)⁻¹).1.mulVec y ∈ _
    rw [ha (((HA.mat (Af F) σ J a)⁻¹).1.mulVec y), Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mulVec]
end GlobalTheory.Mem.Vol.StabGroup


