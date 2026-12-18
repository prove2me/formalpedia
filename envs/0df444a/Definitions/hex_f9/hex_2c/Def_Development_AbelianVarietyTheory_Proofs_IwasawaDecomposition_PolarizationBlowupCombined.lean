-- Prove2me | Definitions.hex_f9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBlowupCombined
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBlowupCombined
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T23:41:23.916601+00:00
-- url     : https://prove2.me/theorems/f92c3b57-7ab2-5dba-917c-5e678d2c9498
-- title:
--   Polarization Blowup Combined
-- statement:
--   Definitions and structural lemmas for Polarization Blowup Combined, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationBlowupCombined.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_b1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkIdComapOfAffine
import Definitions.hex_eb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupPolarizationAmpleStatement
import Definitions.hex_d6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupPolarizationDegreeStatement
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
namespace GlobalTheory.MixedOrder
end GlobalTheory.MixedOrder


