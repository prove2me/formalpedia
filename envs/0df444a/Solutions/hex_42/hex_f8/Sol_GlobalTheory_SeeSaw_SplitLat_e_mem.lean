-- Prove2me | solution 1 for GlobalTheory.SeeSaw.SplitLat.e_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T04:57:59.746489+00:00
-- url     : https://prove2.me/submissions/dca12403-6a9b-45aa-b652-e965cf6b6e51

import Mathlib
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_5c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevAtZ
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Theorems.hex_f6.hex_36.Thm_GlobalTheory_SeeSaw_SplitLat_mem_splitL
import Theorems.hex_42.hex_78.Thm_GlobalTheory_SeeSaw_SplitLat_qX_e
import Theorems.hex_fa.hex_fe.Thm_GlobalTheory_SeeSaw_SplitLat_qY_e
import Theorems.hex_27.hex_2d.Thm_GlobalTheory_SeeSaw_SplitLat_wittDecomposition_coreProj_mul_e_eq_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.LatPair GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.SplitLat
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ}
variable (d : HypDec S S₀ ρ)
variable {d} {L₀ : Lat S₀} {𝔟 : ℕ → FI D}
namespace GlobalTheory.SeeSaw.SplitLat
theorem _root_.solution {w : Fin ρ → D.host.E} (hw : ∀ i : Fin ρ, w i ∈ 𝔟 i) : d.e *ᵥ w ∈ splitL d L₀ 𝔟 := by
  refine (mem_splitL d L₀ 𝔟 _).2 ⟨fun i => ?_, ?_, fun i => ?_⟩
  · rw [Matrix.mulVec_mulVec, qX_e, Matrix.one_mulVec]; exact hw i
  · rw [Matrix.mulVec_mulVec, wittDecomposition_coreProj_mul_e_eq_zero, Matrix.zero_mulVec]; exact zero_mem _
  · rw [Matrix.mulVec_mulVec, qY_e, Matrix.zero_mulVec]; exact zero_mem _
end GlobalTheory.SeeSaw.SplitLat
