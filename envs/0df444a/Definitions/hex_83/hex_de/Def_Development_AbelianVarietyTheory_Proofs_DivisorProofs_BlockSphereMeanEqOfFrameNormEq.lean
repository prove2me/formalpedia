-- Prove2me | Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:30:45.081785+00:00
-- url     : https://prove2.me/theorems/83de9314-785c-56af-9213-f8a7183aa51e
-- title:
--   Block Sphere Mean Eq Of Frame Norm Eq
-- statement:
--   Definitions and structural lemmas for Block Sphere Mean Eq Of Frame Norm Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockSphereMeanEqOfFrameNormEq.lean

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SjIffJensenInequality
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField Module GlobalTheory.ChowHt GlobalTheory.CompHt MeasureTheory
namespace GlobalTheory.SphereMeanFrame
open GlobalTheory.IndefiniteRowSideFullHecke.UnitSphereMeasure
def sphereHomeo {N : ℕ} (e : EuclideanSpace ℂ (Fin (N + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (N + 1))) :
    UnitSphere N ≃ₜ UnitSphere N where
  toFun := sphereMap e
  invFun := sphereMap e.symm
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv z := Subtype.ext (e.apply_symm_apply z.1)
  continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _
end GlobalTheory.SphereMeanFrame


