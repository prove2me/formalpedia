-- Prove2me | Definitions.hex_1f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnipotentRadicalIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnipotentRadicalIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:43:21.227183+00:00
-- url     : https://prove2.me/theorems/1fe6f0b7-3990-5773-a972-366d34dab38d
-- title:
--   Mem Unipotent Radical Iff
-- statement:
--   Definitions and structural lemmas for Mem Unipotent Radical Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemUnipotentRadicalIff.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.UnipSet
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def unipSet (σ : E →ₐ[F] E) {n n₁ : ℕ} (X : Spc F E n) (H : Plane E n n₁) : Subgroup (UA σ X.J) where
  carrier := {u | mat u *ᵥ incV F H.x = incV F H.x ∧
    ∀ z, ∃ a : AE F E, mat u *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z + a • incV F H.x}
  one_mem' := by
    refine ⟨by rw [GlobalTheory.StabHaar.mat_one, Matrix.one_mulVec], fun z => ⟨0, ?_⟩⟩
    rw [GlobalTheory.StabHaar.mat_one, Matrix.one_mulVec, zero_smul, add_zero]
  mul_mem' := by
    rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    refine ⟨?_, fun z => ?_⟩
    · rw [GlobalTheory.StabHaar.mat_mul, ← Matrix.mulVec_mulVec, hv1, hu1]
    · obtain ⟨b, hb⟩ := hv2 z
      obtain ⟨a, ha⟩ := hu2 z
      refine ⟨a + b, ?_⟩
      rw [GlobalTheory.StabHaar.mat_mul, ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_add, Matrix.mulVec_smul, ha, hu1,
        add_smul, add_assoc]
  inv_mem' := by
    rintro u ⟨hu1, hu2⟩
    have e : ∀ w, mat u⁻¹ *ᵥ (mat u *ᵥ w) = w := fun w => by
      rw [Matrix.mulVec_mulVec, GlobalTheory.StabHaar.mat_inv_mul, Matrix.one_mulVec]
    have h1 : mat u⁻¹ *ᵥ incV F H.x = incV F H.x := by
      have := e (incV F H.x); rwa [hu1] at this
    refine ⟨h1, fun z => ?_⟩
    obtain ⟨a, ha⟩ := hu2 z
    refine ⟨-a, ?_⟩
    have := e (incM F H.ι *ᵥ z)
    rw [ha, Matrix.mulVec_add, Matrix.mulVec_smul, h1] at this
    rw [neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq]; exact this
end GlobalTheory.UnipSet


