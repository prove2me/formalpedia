-- Prove2me | solution 1 for GlobalTheory.Mean4O.Setup.CoreWith.reg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:24:20.67892+00:00
-- url     : https://prove2.me/submissions/98be1d33-a460-4fa8-94a8-72d33d4c9a19

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.Setup
variable {D : D7} (O : Setup D)
open GlobalTheory.Mean4O.Setup.CoreWith
variable {O} {x : ToroidalCompactificationData O.s} {P : PolOf x O.Φ} (h : O.CoreWith x P)
include h
namespace GlobalTheory.Mean4O.Setup.CoreWith
theorem _root_.solution : O.met.reg = P.reg := congrArg MetIn.reg h.met
end GlobalTheory.Mean4O.Setup.CoreWith
