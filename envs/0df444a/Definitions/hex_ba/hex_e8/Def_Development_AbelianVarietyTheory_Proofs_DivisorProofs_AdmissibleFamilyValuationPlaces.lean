-- Prove2me | Definitions.hex_ba.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleFamilyValuationPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleFamilyValuationPlaces
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T07:08:25.108171+00:00
-- url     : https://prove2.me/theorems/bae8a4c2-6ed2-5470-932c-3d8d549f32d6
-- title:
--   Admissible Family Valuation Places
-- statement:
--   Definitions and structural lemmas for Admissible Family Valuation Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleFamilyValuationPlaces.lean

import Mathlib
import Mathlib
import Definitions.hex_e7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfLnSymUpdateSubLe
import Definitions.hex_1c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverInducedMetricsArith
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeights
import Definitions.hex_77.hex_af.Def_Development_AutomorphicArithmetic_LocalEmbeddings_PairMain
import Definitions.hex_84.hex_e6.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CovCmpMain
import Definitions.hex_9a.hex_67.Def_Development_AutomorphicArithmetic_DivisorFrames_NormsGiveRationalSections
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


