-- Prove2me | Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingOfComparison
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingOfComparison
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:20:57.549635+00:00
-- url     : https://prove2.me/theorems/f78b3863-fd49-5972-a356-b7c544216bc3
-- title:
--   Lifting Of Comparison
-- statement:
--   Definitions and structural lemmas for Lifting Of Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftingOfComparison.lean

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationExtensionFieldStatement
import Definitions.hex_ea.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicNormLeOneIffValuationStatement
import Definitions.hex_53.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSubextensionPointStatement
import Definitions.hex_07.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelChangeLocallyFiniteTypeStatement
import Definitions.hex_f0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDvrExtensionStatement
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
namespace GlobalTheory.FlatModel
end GlobalTheory.FlatModel
end


