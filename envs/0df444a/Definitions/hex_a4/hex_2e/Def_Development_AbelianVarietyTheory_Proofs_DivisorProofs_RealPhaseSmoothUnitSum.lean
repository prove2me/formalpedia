-- Prove2me | Definitions.hex_a4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPhaseSmoothUnitSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPhaseSmoothUnitSum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T06:43:34.643251+00:00
-- url     : https://prove2.me/theorems/a42ea149-925a-53fa-9570-3326558d430c
-- title:
--   Real Phase Smooth Unit Sum
-- statement:
--   Definitions and structural lemmas for Real Phase Smooth Unit Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealPhaseSmoothUnitSum.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_7e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightZeroSelfIntersectionStatement
import Definitions.hex_fc.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightScalesMultipleStatement
import Definitions.hex_ac.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFunctionHeightWeightEstimateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
open MvPolynomial GlobalTheory.ArInt
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.Mean4O GlobalTheory.HermLB
namespace GlobalTheory.FlatDegZero
end GlobalTheory.FlatDegZero


