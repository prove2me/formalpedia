-- Prove2me | Definitions.hex_10.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisFrameMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisFrameMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:00:58.26042+00:00
-- url     : https://prove2.me/theorems/1004b0b8-457e-52b8-a63f-939ad97d7bbd
-- title:
--   Tangent Basis Frame Map
-- statement:
--   Definitions and structural lemmas for Tangent Basis Frame Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentBasisFrameMap.lean

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTangentPresentationPrime
import Definitions.hex_fe.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PtMapDualBCLeft
import Definitions.hex_a0.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisFrameMapImports
import Definitions.hex_8b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateMapPowEqOneStatement
import Definitions.hex_f9.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateMapOpenImmersionStatement
import Definitions.hex_a0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSchemeFiniteStatement
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSchemeFlatStatement
import Definitions.hex_21.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateDifferenceSectionStatement
import Definitions.hex_6b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateGluedSectionStatement
import Definitions.hex_8c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateUnitTorsionPointStatement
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
open GlobalTheory.FlatModel GlobalTheory.FinPartAt
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
namespace GlobalTheory.FinPartAt
end GlobalTheory.FinPartAt


