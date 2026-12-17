-- Prove2me | Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraicStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraicStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:30:03.607158+00:00
-- url     : https://prove2.me/theorems/65cdce3b-8408-5ea7-8448-ff976073c573
-- title:
--   Closed Point Below Algebraic Statement
-- statement:
--   Definitions and structural lemmas for Closed Point Below Algebraic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointBelowAlgebraicStatement.lean

import Mathlib
import Definitions.hex_99.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraic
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


