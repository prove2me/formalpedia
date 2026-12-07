-- Prove2me | solution 1 for GlobalTheory.HaarFinVol.haarGL_ne_zero_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:56:39.01235+00:00
-- url     : https://prove2.me/submissions/197d1831-4723-4488-9ff1-7d9926990159

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapInfiniteGLHaarMeasureMulLeft
import Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarInfiniteGLLtTopOfInfiniteGLHaarMeasureLtTop
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_7b.hex_24.Thm_GlobalTheory_HaarLeftInv_continuous_detNorm
import Theorems.hex_61.hex_04.Thm_GlobalTheory_HaarLeftInv_isAddHaar_volume
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.HaarFinVol
open GlobalTheory.FlagMeas
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.HaarFinVol
theorem _root_.solution (S : Set (InfinitePlace E → Fin j → Fin j → ℂ)) (hS : IsOpen S)
    (hne : S.Nonempty) (hpos : ∀ x ∈ S, 0 < detNorm E j x) : haarGL E j S ≠ 0 := by
  have hd : Continuous fun x : InfinitePlace E → Fin j → Fin j → ℂ => detNorm E j x :=
    GlobalTheory.HaarLeftInv.continuous_detNorm E j
  haveI := GlobalTheory.HaarLeftInv.isAddHaar_volume E j
  show Measure.withDensity (volume : Measure (InfinitePlace E → Fin j → Fin j → ℂ))
    (fun x => ENNReal.ofReal ((detNorm E j x)⁻¹ ^ j)) S ≠ 0
  have hf : Measurable fun x : InfinitePlace E → Fin j → Fin j → ℂ => ENNReal.ofReal ((detNorm E j x)⁻¹ ^ j) :=
    ((hd.measurable.inv).pow_const j).ennreal_ofReal
  rw [Ne, withDensity_apply_eq_zero' hf.aemeasurable]
  have : {x : InfinitePlace E → Fin j → Fin j → ℂ | ENNReal.ofReal ((detNorm E j x)⁻¹ ^ j) ≠ 0} ∩ S = S :=
    Set.inter_eq_right.2 fun x hx => (ENNReal.ofReal_pos.2 (pow_pos (inv_pos.2 (hpos x hx)) j)).ne'
  rw [this]
  exact hS.measure_ne_zero volume hne
end GlobalTheory.HaarFinVol
