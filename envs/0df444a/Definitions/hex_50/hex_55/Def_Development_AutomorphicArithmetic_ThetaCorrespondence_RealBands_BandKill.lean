-- Prove2me | Definitions.hex_50.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BandKill
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BandKill
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:14:32.745965+00:00
-- url     : https://prove2.me/theorems/5055eff5-1115-527a-99d2-dbf31ad16025
-- title:
--   Band Kill
-- statement:
--   Definitions and structural lemmas for Band Kill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/BandKill.lean

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
import Definitions.hex_68.hex_ac.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_EigBand
import Definitions.hex_7c.hex_eb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Fourier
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


