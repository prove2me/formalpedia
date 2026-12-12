-- Prove2me | Definitions.hex_dc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorLineBundleTrivial
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorLineBundleTrivial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:35:04.307908+00:00
-- url     : https://prove2.me/theorems/dc3f5100-ad39-50da-a6ae-20f4d7528929
-- title:
--   Blowup Divisor Line Bundle Trivial
-- statement:
--   Definitions and structural lemmas for Blowup Divisor Line Bundle Trivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupDivisorLineBundleTrivial.lean

import Mathlib
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMem
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_24.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPhiDivisor
import Definitions.hex_4a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrExtensionClosedPointStatement
import Definitions.hex_6a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrPointBoundaryCompatibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
namespace GlobalTheory.MixedLower
end GlobalTheory.MixedLower


