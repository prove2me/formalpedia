-- Prove2me | Definitions.hex_a4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelMapUniqueness
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelMapUniqueness
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:53:46.469332+00:00
-- url     : https://prove2.me/theorems/a4530aac-4d13-5cf0-ab47-32053956d521
-- title:
--   Integral Model Map Uniqueness
-- statement:
--   Definitions and structural lemmas for Integral Model Map Uniqueness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelMapUniqueness.lean

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_d6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecValAt
import Definitions.hex_3a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelMapExtensionStatement
import Definitions.hex_e9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelOpenNoetherianStatement
import Definitions.hex_8b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelMapFlatExtensionStatement
import Definitions.hex_c2.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitOfDvrUnitStatement
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
namespace GlobalTheory.FlatModel
end GlobalTheory.FlatModel


