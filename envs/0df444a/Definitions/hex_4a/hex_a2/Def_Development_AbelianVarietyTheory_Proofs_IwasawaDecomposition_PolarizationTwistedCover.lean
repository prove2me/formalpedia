-- Prove2me | Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTwistedCover
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTwistedCover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:56:14.808645+00:00
-- url     : https://prove2.me/theorems/4aa2be9d-183a-59e5-86f3-619676be6726
-- title:
--   Polarization Twisted Cover
-- statement:
--   Definitions and structural lemmas for Polarization Twisted Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationTwistedCover.lean

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_c0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOpenImmersionStatement
import Definitions.hex_bf.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorPullback
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_0e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelLabelExtendsOfOrthogonalToExtended
import Definitions.hex_9f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalizationAwayModelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.Models
noncomputable section
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


