-- Prove2me | Definitions.hex_61.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieHaarLeTwoMulTangentNormalizedHaar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieHaarLeTwoMulTangentNormalizedHaar
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T13:17:46.114071+00:00
-- url     : https://prove2.me/theorems/61d0db70-cc3d-5181-b652-1f566253a69e
-- title:
--   Lie Haar Le Two Mul Tangent Normalized Haar
-- statement:
--   Definitions and structural lemmas for Lie Haar Le Two Mul Tangent Normalized Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieHaarLeTwoMulTangentNormalizedHaar.lean

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_cf.hex_be.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LeOfEventuallyDown
import Definitions.hex_9e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateChartBallDistortion
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CovTop.VolUp.LowDens
open Filter Topology Metric Set GlobalTheory.SUVol.DensOne
open scoped NNReal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.CovTop.VolUp.LowDens


