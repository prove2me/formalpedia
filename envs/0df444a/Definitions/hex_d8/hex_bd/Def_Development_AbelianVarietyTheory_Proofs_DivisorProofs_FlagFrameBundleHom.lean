-- Prove2me | Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameBundleHom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameBundleHom
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:05:14.662072+00:00
-- url     : https://prove2.me/theorems/d8bd06db-09e5-5387-ab2d-76332042d1f4
-- title:
--   Flag Frame Bundle Hom
-- statement:
--   Definitions and structural lemmas for Flag Frame Bundle Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameBundleHom.lean

import Mathlib
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagZ GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.FlagQ.Lifts
variable {ι : Type} [Fintype ι] {N : ℕ}
def trGL {K : Type} [Field K] (B : Mat (fun _ : ι => N) K) (hB : ∀ τ, (B τ).det ≠ 0) (τ : ι) : GL (Fin N) K :=
  Matrix.GeneralLinearGroup.mk'' (B τ).transpose (by rw [Matrix.det_transpose]; exact Ne.isUnit (hB τ))
variable {Y : Var ℚ}
end GlobalTheory.FlagQ.Lifts


