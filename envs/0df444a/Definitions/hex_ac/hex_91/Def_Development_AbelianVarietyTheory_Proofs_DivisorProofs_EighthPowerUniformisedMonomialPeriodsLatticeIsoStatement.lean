-- Prove2me | Definitions.hex_ac.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerUniformisedMonomialPeriodsLatticeIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerUniformisedMonomialPeriodsLatticeIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:45:42.767488+00:00
-- url     : https://prove2.me/theorems/ac915f28-5bbc-51b2-a9ec-2d8a6cd717f7
-- title:
--   Eighth Power Uniformised Monomial Periods Lattice Iso Statement
-- statement:
--   Definitions and structural lemmas for Eighth Power Uniformised Monomial Periods Lattice Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerUniformisedMonomialPeriodsLatticeIsoStatement.lean

import Mathlib
import Definitions.hex_64.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerUniformisedMonomialPeriodsLatticeIso
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


