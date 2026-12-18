-- Prove2me | Definitions.hex_0d.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupPolarizationAmple
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupPolarizationAmple
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T22:54:33.876076+00:00
-- url     : https://prove2.me/theorems/0dec12c0-6689-5a9a-a1cd-2a36d6819944
-- title:
--   Blowup Polarization Ample
-- statement:
--   Definitions and structural lemmas for Blowup Polarization Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupPolarizationAmple.lean

import Mathlib
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMem
import Definitions.hex_84.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorAmpleCriterionStatement
import Definitions.hex_66.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorPolarizationPosStatement
import Definitions.hex_1a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorLineBundleTrivialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.MixedLower
end GlobalTheory.MixedLower


