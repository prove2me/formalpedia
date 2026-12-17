-- Prove2me | Definitions.hex_32.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyAmple
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyAmple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:59:40.214485+00:00
-- url     : https://prove2.me/theorems/32cc2e97-4054-54bb-a777-4624536a3e6a
-- title:
--   Eventually Ample
-- statement:
--   Definitions and structural lemmas for Eventually Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EventuallyAmple.lean

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_d6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorLocallyAmpleStatement
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleEventuallyOfLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
namespace GlobalTheory.ShFam.RelAmpleFlag
end GlobalTheory.ShFam.RelAmpleFlag


