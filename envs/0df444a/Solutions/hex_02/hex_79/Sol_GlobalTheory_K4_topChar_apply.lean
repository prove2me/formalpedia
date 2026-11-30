-- Prove2me | solution 1 for GlobalTheory.K4.topChar_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:49:55.201033+00:00
-- url     : https://prove2.me/submissions/1c8973b4-c576-4f54-9005-56450c3fd2e7

import Mathlib
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Mdl
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Theorems.hex_ef.hex_28.Thm_GlobalTheory_K4_isPrimitiveRoot_topZeta
import Theorems.hex_46.hex_61.Thm_GlobalTheory_K4_topGal_topZeta
import Theorems.hex_30.hex_90.Thm_GlobalTheory_K4_topRoot_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ GlobalTheory.NeedB GlobalTheory.KEdge
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
attribute [local instance] algMdl
namespace GlobalTheory.K4
theorem _root_.solution [IsAlgClosed Ω] (X : Tower Ω ε) {M l n : ℕ} (hl : l ≠ 0) (hM : l ^ n ∣ M) {w : X.K}
    (hw : w ∈ topF X M) (hw0 : w ≠ 0) (g : topGal X M) :
    (topChar X M l n w g).toAdd = kum (K := topF X M) (N := l ^ n) (topZeta X M l n) (topRoot X M (l ^ n) w) g := by
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero n hl⟩
  refine kumH_apply (isPrimitiveRoot_topZeta X M hl n) (topGal_topZeta X hl hM) (w := (⟨w, hw⟩ : topF X M))
    (fun h => hw0 (congrArg Subtype.val h)) ?_ g
  rw [topRoot_pow X M (pow_ne_zero n hl) (mdl_le_lev X _ _ hw),
    IsScalarTower.algebraMap_apply (topF X M) (topL X M) (topBar X M)]
  rfl
end GlobalTheory.K4
