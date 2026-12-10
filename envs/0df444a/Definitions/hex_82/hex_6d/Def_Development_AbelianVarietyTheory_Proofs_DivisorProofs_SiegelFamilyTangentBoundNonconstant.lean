-- Prove2me | Definitions.hex_82.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyTangentBoundNonconstant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyTangentBoundNonconstant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T17:30:48.434664+00:00
-- url     : https://prove2.me/theorems/826d0e4d-c77c-54bd-b988-e2707269a636
-- title:
--   Siegel Family Tangent Bound Nonconstant
-- statement:
--   Definitions and structural lemmas for Siegel Family Tangent Bound Nonconstant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelFamilyTangentBoundNonconstant.lean

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_12.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelFamilyTangentDimensionBound
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIffEighthPowerPullback
import Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectEighthPowerPrincipalSiegel
import Definitions.hex_8b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsE8IsSharpBasis
import Definitions.hex_5e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancel
import Definitions.hex_79.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubePolAbelianScheme
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_LiftsToDetOne_adjugate
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.SiegelTangentBound
def acts (W : Matrix (Fin 8) (Fin 8) ℤ) : (Fin 8 × Fin 8) ⊕ Bool → Matrix (Fin 8) (Fin 8) ℤ
  | .inl uv => Matrix.single uv.1 uv.2 1
  | .inr true => (W + W.transpose).adjugate * W
  | .inr false => (W + W.transpose).adjugate * W.transpose
end GlobalTheory.SiegelTangentBound
end


