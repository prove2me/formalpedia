-- Prove2me | Definitions.hex_be.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExists
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExists
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:17:04.700487+00:00
-- url     : https://prove2.me/theorems/bea8af1c-393a-52ee-8dea-69e2c4c40536
-- title:
--   One Parameter Subgroup Exists
-- statement:
--   Definitions and structural lemmas for One Parameter Subgroup Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneParameterSubgroupExists.lean

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
namespace GlobalTheory.CompanionTheory.LieCurve
section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable (E : Type) [Field E] [NumberField E] (a : ℕ)
def expUnit (M : Matrix (Fin a) (Fin a) (Cinf E)) (t : ℝ) : GL (Fin a) (Cinf E) where
  val := NormedSpace.exp (t • M)
  inv := NormedSpace.exp (-(t • M))
  val_inv := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • M)).neg_right, add_neg_cancel, NormedSpace.exp_zero]
  inv_val := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • M)).neg_left, neg_add_cancel, NormedSpace.exp_zero]
def toLieL : Matrix (Fin a) (Fin a) (Cinf E) →L[ℝ] Lie E a :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of.symm
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
end
end GlobalTheory.CompanionTheory.LieCurve


