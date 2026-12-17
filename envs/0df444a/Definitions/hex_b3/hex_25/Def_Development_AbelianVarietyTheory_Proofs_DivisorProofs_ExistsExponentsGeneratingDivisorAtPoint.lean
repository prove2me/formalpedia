-- Prove2me | Definitions.hex_b3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExponentsGeneratingDivisorAtPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExponentsGeneratingDivisorAtPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:06:21.499741+00:00
-- url     : https://prove2.me/theorems/b325de83-4c05-54d5-ac1a-94bbf8ba9b25
-- title:
--   Exists Exponents Generating Divisor At Point
-- statement:
--   Definitions and structural lemmas for Exists Exponents Generating Divisor At Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExponentsGeneratingDivisorAtPoint.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_3f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramHodgeFrameStatement
import Definitions.hex_38.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramDeterminantBoundsStatement
import Definitions.hex_72.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratesLocalPeriodMatrixStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.AnForm.M GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam
open Filter Topology
open Matrix
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open Filter Topology Matrix
open scoped ComplexOrder


