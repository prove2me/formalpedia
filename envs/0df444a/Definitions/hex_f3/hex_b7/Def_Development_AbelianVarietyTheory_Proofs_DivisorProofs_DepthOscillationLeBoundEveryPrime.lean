-- Prove2me | Definitions.hex_f3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOscillationLeBoundEveryPrime
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOscillationLeBoundEveryPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:00:01.163487+00:00
-- url     : https://prove2.me/theorems/f3b7f020-ea1f-5c59-b542-e0ddc1587d81
-- title:
--   Depth Oscillation Le Bound Every Prime
-- statement:
--   Definitions and structural lemmas for Depth Oscillation Le Bound Every Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthOscillationLeBoundEveryPrime.lean

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_dc.hex_ba.Def_Development_AutomorphicArithmetic_CMTraceForms_Places
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_21.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOscillationLargeInertPrimeStatement
import Definitions.hex_c5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOscillationLeAtSmallOddInertPrimeStatement
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOscillationZeroAboveAndDegreeBoundStatement
import Definitions.hex_3e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOscillationLeOddSplitUnramifiedPrimeStatement
import Definitions.hex_6e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOscillationLeAtTwoCmFieldStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
namespace GlobalTheory.RefSum
end GlobalTheory.RefSum


