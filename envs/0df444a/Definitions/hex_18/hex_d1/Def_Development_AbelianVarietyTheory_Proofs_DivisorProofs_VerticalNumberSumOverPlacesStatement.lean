-- Prove2me | Definitions.hex_18.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalNumberSumOverPlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalNumberSumOverPlacesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T06:52:34.361604+00:00
-- url     : https://prove2.me/theorems/18d165cf-5105-5a92-9737-507633d378ff
-- title:
--   Vertical Number Sum Over Places Statement
-- statement:
--   Definitions and structural lemmas for Vertical Number Sum Over Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalNumberSumOverPlacesStatement.lean

import Mathlib
import Definitions.hex_08.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalNumberSumOverPlaces
import Mathlib
import Definitions.hex_e7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfLnSymUpdateSubLe
import Definitions.hex_1c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverInducedMetricsArith
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.LocM
open GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open GlobalTheory.PairTerm
open Classical


