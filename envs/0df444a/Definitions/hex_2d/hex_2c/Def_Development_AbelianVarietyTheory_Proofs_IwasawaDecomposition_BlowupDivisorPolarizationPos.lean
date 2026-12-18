-- Prove2me | Definitions.hex_2d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorPolarizationPos
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorPolarizationPos
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:08:21.982082+00:00
-- url     : https://prove2.me/theorems/2d2cb7a0-ce83-530e-abd0-6f88a068a679
-- title:
--   Blowup Divisor Polarization Pos
-- statement:
--   Definitions and structural lemmas for Blowup Divisor Polarization Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupDivisorPolarizationPos.lean

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_0f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeMultipleRationalSpanStatement
import Definitions.hex_f0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedFormConeRefinementStatement
import Definitions.hex_89.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationRefinedFanLocalStatement
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorLocalEquationStatement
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


