-- Prove2me | Definitions.hex_d9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorAdd
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorAdd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T17:19:53.281675+00:00
-- url     : https://prove2.me/theorems/d99ac39d-8b0e-5e95-b1b1-18c16d9e2fb6
-- title:
--   Phi Divisor Add
-- statement:
--   Definitions and structural lemmas for Phi Divisor Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDivisorAdd.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.TorRef.AddDiv
end GlobalTheory.TorRef.AddDiv


