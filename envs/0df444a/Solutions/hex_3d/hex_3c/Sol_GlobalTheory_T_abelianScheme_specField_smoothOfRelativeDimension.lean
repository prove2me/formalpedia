-- Prove2me | solution 1 for GlobalTheory.T.abelianScheme_specField_smoothOfRelativeDimension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:02:18.520791+00:00
-- url     : https://prove2.me/submissions/b9d08096-d32d-4dbb-93ab-0064a11cc65b

import Mathlib
import Definitions.hex_ea.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSpecFieldSmoothOfRelativeDimension
import Mathlib
import Definitions.hex_ce.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateHonda_73f9b4e24a0ca5bc
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSpecFieldSmoothOfRelativeDimensionStatement
import Theorems.hex_88.hex_62.Thm_GlobalTheory_AbFieldDim_exists_smoothOfRelativeDimension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et
open scoped TensorProduct DirectSum
open ReciprocityTheory.ChartRestriction.G.Semi
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (A : Over (Spec (CommRingCat.of k))) [GrpObj A], IsAbelianScheme A → ∃ g : ℕ, SmoothOfRelativeDimension g A.hom := by
  first | (exact @GlobalTheory.AbFieldDim.exists_smoothOfRelativeDimension) | (exact GlobalTheory.AbFieldDim.exists_smoothOfRelativeDimension) | (intros; apply GlobalTheory.AbFieldDim.exists_smoothOfRelativeDimension  <;> assumption)
end _root_.GlobalTheory.T
