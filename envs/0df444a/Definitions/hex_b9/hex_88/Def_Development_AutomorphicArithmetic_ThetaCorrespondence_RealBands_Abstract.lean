-- Prove2me | Definitions.hex_b9.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Abstract
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Abstract
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:58.751121+00:00
-- url     : https://prove2.me/theorems/b988b373-c533-5c03-a07c-001dcef8db00
-- title:
--   Abstract
-- statement:
--   Definitions and structural lemmas for Abstract, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/Abstract.lean

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
import Definitions.hex_ee.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvEig
import Definitions.hex_e3.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvAssoc
import Definitions.hex_99.hex_d8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BandCc
import Definitions.hex_15.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_KillsOfIdem
import Definitions.hex_50.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BandKill
import Definitions.hex_89.hex_2e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Unfold
import Definitions.hex_03.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_EqZeroOfTest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter UpperTheory.Lit.Cusp
open scoped Topology


