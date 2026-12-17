-- Prove2me | Definitions.hex_07.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootMetricFinitelyManyPlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootMetricFinitelyManyPlacesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:27:07.34973+00:00
-- url     : https://prove2.me/theorems/0701ba60-70a8-5944-852e-1e5987c5f432
-- title:
--   Root Metric Finitely Many Places Statement
-- statement:
--   Definitions and structural lemmas for Root Metric Finitely Many Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootMetricFinitelyManyPlacesStatement.lean

import Mathlib
import Definitions.hex_b8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootMetricFinitelyManyPlaces
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O


