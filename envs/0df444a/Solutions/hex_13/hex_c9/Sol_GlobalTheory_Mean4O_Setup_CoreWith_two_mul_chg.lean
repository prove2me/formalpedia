-- Prove2me | solution 1 for GlobalTheory.Mean4O.Setup.CoreWith.two_mul_chg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:49:18.693229+00:00
-- url     : https://prove2.me/submissions/5c4539ed-8937-47af-95d2-3ed240a5cc15

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Theorems.hex_fa.hex_fa.Thm_GlobalTheory_Mean4O_Setup_CoreWith_hm_eq
import Theorems.hex_23.hex_d7.Thm_GlobalTheory_Mean4O_Setup_CoreWith_h0_eq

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
theorem _root_.solution (c : O.s.Comp) (u : D.what₂.Tau → Fin O.N → ℝ) (σ : D.what₂.LL →+* ℂ) (z : Pts (O.var c) σ) :
    2 * O.chg c none u σ z = phW (metsOf x O.Φ) (refMet x O.Φ) c σ u z := by
  rw [← h.hm_eq, ← h.h0_eq]
  rfl
end GlobalTheory.Mean4O.Setup.CoreWith
