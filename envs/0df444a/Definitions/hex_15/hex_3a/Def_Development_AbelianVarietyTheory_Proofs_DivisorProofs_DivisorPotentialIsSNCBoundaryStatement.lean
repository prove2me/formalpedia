-- Prove2me | Definitions.hex_15.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorPotentialIsSNCBoundaryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorPotentialIsSNCBoundaryStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:55:51.704852+00:00
-- url     : https://prove2.me/theorems/153ad11c-fc5e-58a2-8cfd-d490bab94a50
-- title:
--   Divisor Potential Is SNCBoundary Statement
-- statement:
--   Definitions and structural lemmas for Divisor Potential Is SNCBoundary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorPotentialIsSNCBoundaryStatement.lean

import Mathlib
import Definitions.hex_01.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorPotentialIsSNCBoundary
import Mathlib
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPotentialPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O


