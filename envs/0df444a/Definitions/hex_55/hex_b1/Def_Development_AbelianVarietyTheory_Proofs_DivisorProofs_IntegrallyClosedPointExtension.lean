-- Prove2me | Definitions.hex_55.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedPointExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedPointExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:59:18.493955+00:00
-- url     : https://prove2.me/theorems/55b173a6-8bb4-5f37-8bc1-6e8a561a1a73
-- title:
--   Integrally Closed Point Extension
-- statement:
--   Definitions and structural lemmas for Integrally Closed Point Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedPointExtension.lean

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTangentPresentationPrime
import Definitions.hex_39.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedGenericExtensionStatement
import Definitions.hex_16.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedPointLevelExtendsStatement
import Definitions.hex_ae.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointLatticeEvaluationStatement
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
open GlobalTheory.FlatModel
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
namespace GlobalTheory.FlatModel
end GlobalTheory.FlatModel


