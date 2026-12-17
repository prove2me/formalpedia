-- Prove2me | Definitions.hex_70.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationComponentHolomorphicBoundedDomainStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationComponentHolomorphicBoundedDomainStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:40:03.334439+00:00
-- url     : https://prove2.me/theorems/70ca33fd-4c33-5ec4-b4cd-da4c8ba9d7e8
-- title:
--   Uniformisation Component Holomorphic Bounded Domain Statement
-- statement:
--   Definitions and structural lemmas for Uniformisation Component Holomorphic Bounded Domain Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformisationComponentHolomorphicBoundedDomainStatement.lean

import Mathlib
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationComponentHolomorphicBoundedDomain
import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_a5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagComponentDimAndBaseDim
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open MeasureTheory Formalism.DegreeFormula GlobalTheory.TrueCx
open scoped Matrix ComplexOrder


