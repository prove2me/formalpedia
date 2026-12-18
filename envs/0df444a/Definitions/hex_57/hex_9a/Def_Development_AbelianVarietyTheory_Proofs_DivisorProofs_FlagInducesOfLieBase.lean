-- Prove2me | Definitions.hex_57.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagInducesOfLieBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagInducesOfLieBase
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T23:58:27.115495+00:00
-- url     : https://prove2.me/theorems/579a038a-e98c-5d6f-b321-f9059248dea8
-- title:
--   Flag Induces Of Lie Base
-- statement:
--   Definitions and structural lemmas for Flag Induces Of Lie Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagInducesOfLieBase.lean

import Mathlib
import Definitions.hex_3e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagInduces
import Definitions.hex_0a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieFrames
import Definitions.hex_d2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseIff
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_34.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithBaseHermitianVectorBundlesStatement
import Definitions.hex_a9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithBaseHermitianBundlesSecondStatement
import Definitions.hex_21.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithBaseHermitianBundlesThirdStatement
import Definitions.hex_2f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithBaseHermitianBundlesFourthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagCov
end GlobalTheory.FlagCov
end


