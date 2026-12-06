-- Prove2me | solution 2 for GlobalTheory.Mem.RowSides.goodForm_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:22.490122+00:00
-- url     : https://prove2.me/submissions/985ea86f-1cfe-4b38-a79f-172db8a3d926

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_63.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunIffRowSlopeBound
import Definitions.hex_1c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfRangeEq
import Theorems.hex_ac.hex_b6.Thm_GlobalTheory_Mem_RowSides_goodForm_apply
import Theorems.hex_73.hex_75.Thm_GlobalTheory_Mem_RowSides_mem_lvlForms_iff
import Theorems.hex_e2.hex_81.Thm_Formalism_L2_DIV_CSD_gaMat_mulVec_equivFun
import Theorems.hex_2b.hex_f5.Thm_Formalism_L2_DIV_good_part_spec
import Theorems.hex_d2.hex_b9.Thm_Formalism_L2_DIV_group_action_matrix_hom
import Theorems.hex_97.hex_17.Thm_Formalism_L2_DIV_idempotent_central
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.BasicNotions
open scoped Matrix InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowSides
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
namespace GlobalTheory.Mem.RowSides
theorem _root_.solution (hX : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ) (f : B.S.Forms) :
    (∃ u, goodForm B ℓ u = f) ↔ f ∈ lvlForms B.S B.r ℓ.P ℓ.ψ ∧ B.S.gaOp B.r (idemOf ℓ.X) f = f := by
  have h1 := good_part_spec K B.S G B.r ℓ.X hX ℓ.P ℓ.ψ
  have hid : idemOf ℓ.X * idemOf ℓ.X = idemOf ℓ.X := (idempotent_central K G ℓ.X hX).1
  rw [mem_lvlForms_iff]
  constructor
  · rintro ⟨u, rfl⟩
    have hm : (B.vE ℓ).mulVec u ∈ LinearMap.range (B.S.V0E B.r ℓ.X ℓ.P ℓ.ψ).mulVecLin := ⟨u, rfl⟩
    rw [h1] at hm
    obtain ⟨⟨z, hz⟩, hl⟩ := hm
    refine ⟨by rw [goodForm_apply, LinearEquiv.apply_symm_apply]; exact hl, ?_⟩
    apply B.S.basis.equivFun.injective
    rw [← CSD.gaMat_mulVec_equivFun, goodForm_apply, LinearEquiv.apply_symm_apply, ← hz, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, ← (group_action_matrix_hom K B.S G B.r).2, hid]
  · rintro ⟨hl, he⟩
    have hm : B.S.basis.equivFun f ∈ LinearMap.range (B.S.V0E B.r ℓ.X ℓ.P ℓ.ψ).mulVecLin := by
      rw [h1]
      exact ⟨⟨B.S.basis.equivFun f, by rw [Matrix.mulVecLin_apply, CSD.gaMat_mulVec_equivFun, he]⟩, hl⟩
    obtain ⟨u, hu⟩ := hm
    refine ⟨u, ?_⟩
    rw [goodForm_apply, LinearEquiv.symm_apply_eq]
    exact hu
end GlobalTheory.Mem.RowSides
