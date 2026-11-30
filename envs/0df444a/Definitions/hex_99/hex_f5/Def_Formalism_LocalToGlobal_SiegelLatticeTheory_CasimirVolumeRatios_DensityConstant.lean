-- Prove2me | Definitions.hex_99.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_DensityConstant
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_DensityConstant
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:29:54.357472+00:00
-- url     : https://prove2.me/theorems/99f572e2-7bae-52e9-b8b5-6af986470074
-- title:
--   Density Constant
-- statement:
--   Definitions and structural lemmas for Density Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/DensityConstant.lean

import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
import Definitions.hex_c3.hex_cd.Def_Formalism_FlagUnipotentLattices_CoveringRadius2
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.S.S7.DensityConstant
open Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates
open Formalism.HermitianLatticeCounting.S7 (dimN Vsph)
def densityConstant (X : CData) (J : ℕ) (c : Composition J) : ℝ :=
  (X.I.rd / 2) ^ (-((X.I.f : ℝ) * (dimN c.blocksFun (X.I.n - 2 * J) : ℝ) / 2)) *
    (2 : ℝ) ^ (-((X.I.f : ℝ) * ((X.I.n : ℝ) * (J : ℝ) - (J : ℝ) ^ 2 + (J : ℝ) / 2))) *
    (Vsph (X.I.n - X.qq) * Vsph X.qq /
      (Vsph (X.I.n - X.qq - J) * Vsph (X.qq - J) * ∏ i, Vsph (c.blocksFun i))) ^ X.I.f *
    cn_res X ^ c.length *
    (∏ i, ∏ l ∈ Finset.Icc 2 (c.blocksFun i), ‖NumberField.dedekindZeta X.I.E (l : ℂ)‖) /
    ∏ M ∈ Finset.Ioc (X.I.n - 2 * J) X.I.n, Formalism.HermitianLatticesTheory.lValEta X.I.E M
end Formalism.L2.S.S7.DensityConstant
end


