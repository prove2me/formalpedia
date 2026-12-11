-- Prove2me | Definitions.hex_00.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiabelianExtensionDvr
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiabelianExtensionDvr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T16:55:26.404184+00:00
-- url     : https://prove2.me/theorems/007eadee-2880-5b54-8f9f-ec00211fdcf2
-- title:
--   Exists Semiabelian Extension Dvr
-- statement:
--   Definitions and structural lemmas for Exists Semiabelian Extension Dvr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSemiabelianExtensionDvr.lean

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorArcBlowup
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMonomialLevelFormDvr
import Definitions.hex_15.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFiniteExtPelUnif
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
open scoped CategoryTheory.Obj
namespace GlobalTheory.TraitUnif
end GlobalTheory.TraitUnif


