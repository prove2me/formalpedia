-- Prove2me | Definitions.hex_9a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyPolarizationAmple
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyPolarizationAmple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:59:48.304954+00:00
-- url     : https://prove2.me/theorems/9ac24740-c899-514a-876a-ae37473020fc
-- title:
--   Siegel Family Polarization Ample
-- statement:
--   Definitions and structural lemmas for Siegel Family Polarization Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyPolarizationAmple.lean

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_57.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyNormalCompactifyStatement
import Definitions.hex_a8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyProperExtensionStatement
import Definitions.hex_bc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilySemiabelianExtendsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
noncomputable section
namespace GlobalTheory.SiegLoc.PolPull
end GlobalTheory.SiegLoc.PolPull


