-- Prove2me | Definitions.hex_d3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRingEquivCoeffConj
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRingEquivCoeffConj
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T06:40:47.598976+00:00
-- url     : https://prove2.me/theorems/d33db469-033b-516a-85ca-01920c4e46ce
-- title:
--   Exists Ring Equiv Coeff Conj
-- statement:
--   Definitions and structural lemmas for Exists Ring Equiv Coeff Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRingEquivCoeffConj.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_82.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInjectiveCuspExpansionRingHomStatement
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisConjugateModularFunctionSomeLevelStatement
import Definitions.hex_cf.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularFunctionRingOverIffHasSomeLevelOverStatement
import Definitions.hex_e8.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHahnSeriesScaleTwistRingHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
namespace GlobalTheory.FN
end GlobalTheory.FN


