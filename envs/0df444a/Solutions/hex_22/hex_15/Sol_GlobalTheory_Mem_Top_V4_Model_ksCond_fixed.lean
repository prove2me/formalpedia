-- Prove2me | solution 1 for GlobalTheory.Mem.Top.V4.Model.ksCond_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:27:49.721727+00:00
-- url     : https://prove2.me/submissions/708404a3-b73a-409d-b4b1-a3ca87379efc

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsMuIsRamified
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsParametersOver
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
import Definitions.hex_e4.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStagesClauses
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Mem_BaseEnl_exists_enl
import Theorems.hex_5c.hex_0e.Thm_GlobalTheory_Mem_Top_Enl_KsC_eq
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Mem_Top_Enl_fixedCoefficientField_eq
import Theorems.hex_1c.hex_61.Thm_GlobalTheory_Mem_Top_Inh_exists_fixed
import Theorems.hex_90.hex_b0.Thm_GlobalTheory_Mem_Top_V4_Model_ev_all
import Theorems.hex_6f.hex_4f.Thm_GlobalTheory_Mem_Top_V4_Model_someBase_pre
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4 GlobalTheory.Mem.Top.V4.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
theorem solution : KsCond fun B _ => B.KsC = (someBase B.toPre).KsC := by
  refine ⟨ev_all fun K B₀ f₀ S₁ S₂ _ h₁ h₂ => ?_, fun B B' f f' e _ h => by rw [e.KsC_eq, e.1, h]⟩
  obtain ⟨B₁, e₁, k₁, l₁⟩ := Inh.exists_fixed (someBase B₀.toPre) (S₁ (someBase B₀.toPre).KsC) (h₁ _)
  obtain ⟨B, e, l₂⟩ := BaseEnl.exists_enl B₁ (S₂ (someBase B₀.toPre).KsC B₁.fixedCoefficientFieldInComplex) (h₂ _ _)
  have hk : B.KsC = (someBase B₀.toPre).KsC := e.KsC_eq.trans k₁
  have e' : B.toPre = B₀.toPre := (e.1.trans e₁).trans (someBase_pre _)
  refine ⟨B, e' ▸ f₀, e', by simp, by rw [hk, e'], ?_⟩
  rw [hk, Has₂, e.fixedCoefficientField_eq]
  exact ⟨l₁, l₂⟩
