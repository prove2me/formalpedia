-- Prove2me | Definitions.hex_d0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityOfTriangular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityOfTriangular
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:45:38.933556+00:00
-- url     : https://prove2.me/theorems/d02d95da-49dc-5db2-9ebb-d2b5cb1a341f
-- title:
--   Jacobian Density Of Triangular
-- statement:
--   Definitions and structural lemmas for Jacobian Density Of Triangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobianDensityOfTriangular.lean

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective
import Theorems.hex_aa.hex_c0.Thm_GlobalTheory_MixDens_NormalCoord_chg_submatrix_emb
import Theorems.hex_62.hex_0c.Thm_GlobalTheory_MixDens_NormalCoord_conn_zero_vec
import Theorems.hex_94.hex_39.Thm_GlobalTheory_MixDens_NormalCoord_ddbar_rootWt
import Theorems.hex_06.hex_70.Thm_GlobalTheory_MixDens_NormalCoord_det_low
import Theorems.hex_2f.hex_75.Thm_GlobalTheory_MixDens_NormalCoord_emb_injective
import Theorems.hex_40.hex_8a.Thm_GlobalTheory_MixDens_NormalCoord_norm_diag_prod_eq_jacDens
import Theorems.hex_b8.hex_7e.Thm_GlobalTheory_MixDens_NormalCoord_sum_low_signed
import Theorems.hex_06.hex_6e.Thm_GlobalTheory_Specialise_LocAt_emb_injective
import Theorems.hex_f5.hex_11.Thm_PIW_ENSpec_emb_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MixDens.NormalCoordBase
section Frame
open GlobalTheory.MixDens GlobalTheory.CovTest GlobalTheory.VB GlobalTheory.CxPts GlobalTheory.Points
end Frame
end GlobalTheory.MixDens.NormalCoordBase
namespace GlobalTheory.ArchLim.NormalBase
open GlobalTheory.MixDens.NormalCoordBase
open GlobalTheory.MixDens.NormalCoord (emb_injective chg_submatrix_emb sum_low_signed norm_diag_prod_eq_jacDens det_low
  ddbar_rootWt conn_zero_vec)
end GlobalTheory.ArchLim.NormalBase


