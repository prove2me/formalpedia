-- Prove2me | Definitions.hex_30.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannRochHomDualAverage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannRochHomDualAverage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:56:28.85285+00:00
-- url     : https://prove2.me/theorems/30803138-521e-5b11-ad7c-e5cd862490e6
-- title:
--   Riemann Roch Hom Dual Average
-- statement:
--   Definitions and structural lemmas for Riemann Roch Hom Dual Average, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannRochHomDualAverage.lean

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_c7.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerCharHomAdditiveShortExactStatement
import Definitions.hex_50.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiHomModAddOfGenRankEqZero
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsheafOfStructureTorsionQuotientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
namespace GlobalTheory.RRDev
end GlobalTheory.RRDev


