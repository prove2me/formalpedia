-- Prove2me | Definitions.hex_be.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothUnitaryHomSpaceDimension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothUnitaryHomSpaceDimension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:46:41.073967+00:00
-- url     : https://prove2.me/theorems/be7e34c3-aea4-5489-b683-0528d50aff17
-- title:
--   Smooth Unitary Hom Space Dimension
-- statement:
--   Definitions and structural lemmas for Smooth Unitary Hom Space Dimension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothUnitaryHomSpaceDimension.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguezStatement
import Definitions.hex_39.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairContragredientQuotientStatement
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexiveStatement
import Definitions.hex_4e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaCorrespondenceLargeRank
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.SplitFlip Matrix
open scoped TensorProduct
namespace GlobalTheory.HoweFlipPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def trH (m n : ℕ) : Matrix (Fin m) (Fin n) k ≃ₜ Matrix (Fin n) (Fin m) k where
  toFun := Matrix.transpose
  invFun := Matrix.transpose
  left_inv := Matrix.transpose_transpose
  right_inv := Matrix.transpose_transpose
  continuous_toFun := continuous_id.matrix_transpose
  continuous_invFun := continuous_id.matrix_transpose
def trSB (m n : ℕ) : SB (Matrix (Fin m) (Fin n) k) →ₗ[ℂ] SB (Matrix (Fin n) (Fin m) k) where
  toFun Φ := ⟨fun Y => (Φ : Matrix (Fin m) (Fin n) k → ℂ) Yᵀ,
    Φ.2.1.comp_continuous continuous_id.matrix_transpose, Φ.2.2.comp_homeomorph (trH n m)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def chi (d : ℕ) (ν α : kˣ →* ℂˣ) : GL (Fin d) k →* ℂˣ :=
  (α / ν).comp (Matrix.GeneralLinearGroup.det.comp (SplitFlip.invT (k := k) (D := Fin d)))
variable {n d : ℕ} {ν α : kˣ →* ℂˣ} {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
def flipRep (ν α : kˣ →* ℂˣ) (π : Representation ℂ (GL (Fin d) k) U) : Representation ℂ (GL (Fin d) k) U :=
  twist (π.comp (SplitFlip.invT (k := k) (D := Fin d))) (chi d ν α)
end GlobalTheory.HoweFlipPair


