-- Prove2me | solution 1 for GlobalTheory.CuspRep.CuspidalL2GL.SpecModel.discrete_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:49:03.168792+00:00
-- url     : https://prove2.me/submissions/f31f6b8e-1e40-4bfb-a855-f5b4e34e2037

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Theorems.hex_e9.hex_0b.Thm_GlobalTheory_CuspRep_CuspidalL2GL_SpecModel_finiteDimensional_zero
import Theorems.hex_cb.hex_fa.Thm_GlobalTheory_CuspRep_CuspidalL2GL_isUnitaryRep_Rcusp
import Theorems.hex_f0.hex_bb.Thm_GlobalTheory_Cusp_isUnitaryRep_Rcusp
import Theorems.hex_b5.hex_79.Thm_GlobalTheory_DiscreteSum_EnoughCompact_isDiscreteSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.IdeleCovolume
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspRep.CuspidalL2GL.SpecModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CuspRep.CuspidalL2GL.SpecModel
theorem _root_.solution (μ : Measure (GA E 0)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] : IsDiscreteSum (Rcusp μ) := by
  have := finiteDimensional_zero μ
  exact EnoughCompact.isDiscreteSum (isUnitaryRep_Rcusp μ) fun v hv =>
    ⟨ContinuousLinearMap.id ℂ _, isCompactOperator_of_locallyCompactSpace_rng _, fun _ _ _ => rfl, hv⟩
end GlobalTheory.CuspRep.CuspidalL2GL.SpecModel
