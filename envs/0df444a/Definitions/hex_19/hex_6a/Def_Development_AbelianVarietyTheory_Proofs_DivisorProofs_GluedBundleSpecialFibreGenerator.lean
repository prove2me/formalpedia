-- Prove2me | Definitions.hex_19.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedBundleSpecialFibreGenerator
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedBundleSpecialFibreGenerator
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:07:00.398307+00:00
-- url     : https://prove2.me/theorems/196ada46-fc2f-59e2-a05c-66c0c764559d
-- title:
--   Glued Bundle Special Fibre Generator
-- statement:
--   Definitions and structural lemmas for Glued Bundle Special Fibre Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GluedBundleSpecialFibreGenerator.lean

import Mathlib
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNatCastRes
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedSpecialFibreGlobalField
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
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
open GlobalTheory.UnitGlue
namespace GlobalTheory.UnitGlue
open GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits
end GlobalTheory.UnitGlue


