-- Prove2me | Definitions.hex_4d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardRationalPointsFixerTorusClassesLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardRationalPointsFixerTorusClassesLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T08:31:08.376709+00:00
-- url     : https://prove2.me/theorems/4d46dac0-35fb-5537-93c5-fd883e3af7e8
-- title:
--   Card Rational Points Fixer Torus Classes Le
-- statement:
--   Definitions and structural lemmas for Card Rational Points Fixer Torus Classes Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardRationalPointsFixerTorusClassesLe.lean

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_e6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSectionCommuteOfFixesIsotropicColumnsStatement
import Definitions.hex_82.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLeMulOfUnipotentCoverDiscreteSubgroupStatement
import Definitions.hex_0b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicUnipotentRadicalCoveredByLeviConjugatesStatement
import Definitions.hex_a9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFixatorEqUnipotentRadicalMulCommonFixatorStatement
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicFrameDecompositionSubgroupPropertiesStatement
import Definitions.hex_37.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFixatorOfColumnsIsSemidirectLatticeStatement
import Definitions.hex_df.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCompactInterUnitaryRationalPointsStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
namespace GlobalTheory.SphEis
end GlobalTheory.SphEis


