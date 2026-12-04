-- Prove2me | Definitions.hex_4c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateLatticeMeansPosLogAreaThetaBounded
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateLatticeMeansPosLogAreaThetaBounded
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:19:47.808627+00:00
-- url     : https://prove2.me/theorems/4cfc4efd-3a2f-5395-bc61-9b08195df195
-- title:
--   Conjugate Lattice Means Pos Log Area Theta Bounded
-- statement:
--   Definitions and structural lemmas for Conjugate Lattice Means Pos Log Area Theta Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConjugateLatticeMeansPosLogAreaThetaBounded.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedTheta
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
namespace GlobalTheory.ArchFree.means
open GlobalTheory.PositiveMeans
end GlobalTheory.ArchFree.means


