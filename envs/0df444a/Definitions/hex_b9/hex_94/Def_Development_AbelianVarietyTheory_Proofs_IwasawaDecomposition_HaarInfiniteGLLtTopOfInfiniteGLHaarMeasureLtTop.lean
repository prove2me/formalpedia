-- Prove2me | Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarInfiniteGLLtTopOfInfiniteGLHaarMeasureLtTop
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarInfiniteGLLtTopOfInfiniteGLHaarMeasureLtTop
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T20:49:57.995288+00:00
-- url     : https://prove2.me/theorems/b9942465-ad49-5e72-9ce4-c23c49aa2ada
-- title:
--   Haar Infinite GLLt Top Of Infinite GLHaar Measure Lt Top
-- statement:
--   Definitions and structural lemmas for Haar Infinite GLLt Top Of Infinite GLHaar Measure Lt Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HaarInfiniteGLLtTopOfInfiniteGLHaarMeasureLtTop.lean

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapInfiniteGLHaarMeasureMulLeft
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
namespace GlobalTheory.HaarFinVol
open GlobalTheory.FlagMeas
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
def entP (y : GL (Fin j) (Cinf E)) : InfinitePlace E → Fin j → Fin j → ℂ :=
  fun w a b => (y : Matrix (Fin j) (Fin j) (Cinf E)) a b w
def ent (y : GL (Fin j) (Cinf E)) : MatInf E j := entP E j y
def swapH : Matrix (Fin j) (Fin j) (Cinf E) ≃ₜ (InfinitePlace E → Fin j → Fin j → ℂ) where
  toFun M w a b := M a b w
  invFun x := Matrix.of fun a b w => x w a b
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun w => continuous_pi fun a => continuous_pi fun b =>
    (continuous_apply w).comp ((continuous_apply b).comp (continuous_apply a))
  continuous_invFun := continuous_pi fun a => continuous_pi fun b => continuous_pi fun w =>
    (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply w))
variable [MeasurableSpace (GL (Fin j) (Cinf E))] [BorelSpace (GL (Fin j) (Cinf E))]
def nuGL : Measure (GL (Fin j) (Cinf E)) := (haarGL E j).comap (ent E j)
end GlobalTheory.HaarFinVol


