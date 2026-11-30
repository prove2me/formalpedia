-- Prove2me | solution 1 for GlobalTheory.Alc.good_nablaSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:40:14.922306+00:00
-- url     : https://prove2.me/submissions/c5b8d348-c9c8-4857-aa33-c5c23b2b7f74

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_d1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationOperatorsRelationsDivPowBaseChangStatement
import Definitions.hex_71.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationOperatorsActionOnRowWeightStatement
import Definitions.hex_f0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationMemOfIsGLSchemeSubmoduleStatement
import Definitions.hex_49.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedHomogeneousComponentMemOfGLSchemeSubmoduStatement
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GLSchemeSubmoduleStableUnderRowPermStatement
import Definitions.hex_36.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsRowOperatorStableDualWeylAndGLSubmodules
import Theorems.hex_33.hex_80.Thm_GlobalTheory_Alc_rename_rowPerm_eq_rowAct
import Theorems.hex_73.hex_eb.Thm_Formalism_GradedWeylDivisibility_dualWeylRowGraded
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_48.hex_a4.Thm_Formalism_GradedWeylDivisibility_rowDivStable
import Theorems.hex_67.hex_bc.Thm_GlobalTheory_T_rowPolarizationOperators_relations_divPow_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
noncomputable section
open GlobalTheory GlobalTheory.Alc
namespace GlobalTheory.Alc
theorem _root_.solution (k : Type) [Field k] (N : ℕ) (lam : DomWeight N) : Good (nablaSq k N lam) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b f hf
    rw [(GlobalTheory.T.rowPolarizationOperators_relations_divPow_baseChange k N N).2.1 a b f]
    exact rowDivStable k N N _ a b 1 f hf
  · intro μ f hf
    exact dualWeylRowGraded k N N _ μ f hf
  · intro σ f hf
    rw [rename_rowPerm_eq_rowAct]
    exact dualWeylRowStable k N N _ _ f hf
end GlobalTheory.Alc
