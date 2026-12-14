-- Prove2me | Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOscillationLeAtTwoCmField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOscillationLeAtTwoCmField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:49:10.284479+00:00
-- url     : https://prove2.me/theorems/c337a2e2-4e6f-567a-bfe7-c3210e71ee00
-- title:
--   Depth Oscillation Le At Two Cm Field
-- statement:
--   Definitions and structural lemmas for Depth Oscillation Le At Two Cm Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthOscillationLeAtTwoCmField.lean

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_dc.hex_ba.Def_Development_AutomorphicArithmetic_CMTraceForms_Places
import Definitions.hex_25.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorDepthBetweenZeroAndBoundStatement
import Definitions.hex_e1.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanUpperBoundBigFactorsPlaceAboveTwoStatement
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_dc.hex_bf.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitQuadraticRamification_not_isBig_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.RefSum
open GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes (IsIntHom IsOrbit FrobOnType embX primeBelow SplitInK InertInK)
open GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters (HasChars)
open GlobalTheory.IndefiniteRowSideFullHecke.FactorDepthInertBounds (boundAll boundInert boundFine)
set_option autoImplicit false
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.SplitQuadraticRamification (IsBig sumSmallSpread not_isBig_iff)
namespace GlobalTheory.RefSum
end GlobalTheory.RefSum


