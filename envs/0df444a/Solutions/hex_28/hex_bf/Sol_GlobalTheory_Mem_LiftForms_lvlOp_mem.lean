-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.lvlOp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:01.907259+00:00
-- url     : https://prove2.me/submissions/ed8b1dd9-92b1-4dc0-8d4e-8ae6c8b36e4c

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Theorems.hex_a5.hex_0e.Thm_GlobalTheory_Mem_LiftForms_lvlForm_apply
import Theorems.hex_2a.hex_ee.Thm_GlobalTheory_Mem_LiftForms_range_lvlE
import Theorems.hex_63.hex_06.Thm_GlobalTheory_Mem_LiftForms_gaOp_mem
import Theorems.hex_f5.hex_c3.Thm_GlobalTheory_Mem_LiftForms_lvlE_lvlOp
import Theorems.hex_34.hex_a5.Thm_GlobalTheory_Mem_LiftForms_lvlForm_lvlOp
import Theorems.hex_56.hex_f1.Thm_GlobalTheory_Mem_LiftForms_lvlE_lE
import Theorems.hex_54.hex_48.Thm_GlobalTheory_Mem_LiftForms_mem_Z0_iff
import Theorems.hex_ff.hex_f4.Thm_GlobalTheory_Mem_LiftForms_range_zE
import Theorems.hex_bd.hex_62.Thm_GlobalTheory_Mem_LiftForms_range_vE
import Theorems.hex_9c.hex_d6.Thm_Formalism_L2_DIV_BlockDat_lf_lvlE_inj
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
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
namespace GlobalTheory.Mem.LiftForms
theorem _root_.solution (h : BlockHyp B ℓ v0 s) (hZ : ∀ g, ∀ f ∈ Z, B.r g f ∈ Z) (x : Fin (B.S.lvlDim B.r ℓ.P ℓ.ψ) → K)
    (hx : lvlForm B.S B.r ℓ.P ℓ.ψ x ∈ Z) :
    ∃ z, B.lE ℓ Z *ᵥ z = B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X) *ᵥ x := by
  have hm : B.S.lvlE B.r ℓ.P ℓ.ψ *ᵥ (B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X) *ᵥ x) ∈ LinearMap.range (B.vE ℓ).mulVecLin := by
    rw [range_vE h]
    refine ⟨⟨_, (lvlE_lvlOp h x).symm⟩, ?_⟩
    rw [← range_lvlE]
    exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := hm
  rw [Matrix.mulVecLin_apply] at hw
  have hw0 : w ∈ B.Z0 ℓ Z := by
    rw [mem_Z0_iff, hw, ← lvlForm_apply, lvlForm_lvlOp h]
    exact gaOp_mem _ _ hZ _ hx
  rw [← range_zE] at hw0
  obtain ⟨z, rfl⟩ := hw0
  refine ⟨z, BlockDat.lf_lvlE_inj ?_⟩
  show B.S.lvlE B.r ℓ.P ℓ.ψ *ᵥ _ = B.S.lvlE B.r ℓ.P ℓ.ψ *ᵥ _
  rw [lvlE_lE h, ← hw]
  rfl
end GlobalTheory.Mem.LiftForms
