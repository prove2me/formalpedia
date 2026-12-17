-- Prove2me | Definitions.hex_d6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorLocallyAmpleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorLocallyAmpleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:27:19.283229+00:00
-- url     : https://prove2.me/theorems/d6f01c83-b018-5077-9e97-f4ffaa2f23ce
-- title:
--   Flag Root Divisor Locally Ample Statement
-- statement:
--   Definitions and structural lemmas for Flag Root Divisor Locally Ample Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRootDivisorLocallyAmpleStatement.lean

import Mathlib
import Definitions.hex_8f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorLocallyAmple
import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
open scoped TensorProduct ContDiff


