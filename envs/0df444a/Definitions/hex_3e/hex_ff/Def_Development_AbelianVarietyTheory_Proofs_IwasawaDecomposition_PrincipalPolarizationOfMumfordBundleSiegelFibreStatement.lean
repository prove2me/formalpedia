-- Prove2me | Definitions.hex_3e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalPolarizationOfMumfordBundleSiegelFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalPolarizationOfMumfordBundleSiegelFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:44:49.626504+00:00
-- url     : https://prove2.me/theorems/3effcff4-2542-580c-975d-c28b60f09d4b
-- title:
--   Principal Polarization Of Mumford Bundle Siegel Fibre Statement
-- statement:
--   Definitions and structural lemmas for Principal Polarization Of Mumford Bundle Siegel Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrincipalPolarizationOfMumfordBundleSiegelFibreStatement.lean

import Mathlib
import Definitions.hex_8f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalPolarizationOfMumfordBundleSiegelFibre
import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory.LN GlobalTheory
open scoped CategoryTheory.Obj


