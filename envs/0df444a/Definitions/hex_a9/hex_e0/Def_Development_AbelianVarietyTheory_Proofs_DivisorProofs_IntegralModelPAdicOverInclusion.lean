-- Prove2me | Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelPAdicOverInclusion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelPAdicOverInclusion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:50:51.282409+00:00
-- url     : https://prove2.me/theorems/a9e0bfab-d971-5900-a737-b7e621732bf3
-- title:
--   Integral Model PAdic Over Inclusion
-- statement:
--   Definitions and structural lemmas for Integral Model PAdic Over Inclusion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelPAdicOverInclusion.lean

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_6d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelPAdicComparisonStatement
import Definitions.hex_8f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BLieLieComb
import Definitions.hex_dc.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCombinationLieGroupPullbackStatement
import Definitions.hex_06.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCombAtGBaseChangeStatement
import Definitions.hex_ad.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointOnModelPullbackCompatibleStatement
import Definitions.hex_fe.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointModelAbelianMapStatement
import Definitions.hex_d1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackTangentCombinationStatement
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlatModel
end GlobalTheory.FlatModel
end


