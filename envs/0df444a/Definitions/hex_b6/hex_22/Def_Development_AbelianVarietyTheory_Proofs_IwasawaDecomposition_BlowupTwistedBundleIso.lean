-- Prove2me | Definitions.hex_b6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupTwistedBundleIso
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupTwistedBundleIso
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T17:27:52.109884+00:00
-- url     : https://prove2.me/theorems/b62213d2-e8aa-5147-9559-c812b96b386d
-- title:
--   Blowup Twisted Bundle Iso
-- statement:
--   Definitions and structural lemmas for Blowup Twisted Bundle Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupTwistedBundleIso.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.PolClass
open GlobalTheory.CechPic
end GlobalTheory.PolClass


