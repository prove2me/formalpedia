-- Prove2me | Definitions.hex_50.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceEPowerHighestWeightValueGeneratingSeries
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceEPowerHighestWeightValueGeneratingSeries
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:06:19.909308+00:00
-- url     : https://prove2.me/theorems/50e94335-c9c7-47dd-a1f8-fcd4b6a148eb
-- title:
--   Trace EPower Highest Weight Value Generating Series
-- statement:
--   Definitions and structural lemmas for Trace EPower Highest Weight Value Generating Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TraceEPowerHighestWeightValueGeneratingSeries.lean

import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
namespace GlobalTheory.Alc
end GlobalTheory.Alc
namespace GlobalTheory.Alc
def hcRowSeries (R : Type) [CommRing R] {N : ℕ} (μ : Fin N → R) (i : Fin N) : PowerSeries R :=
  PowerSeries.mk fun k => ∑ l, (hcMat R μ ^ k) i l
end GlobalTheory.Alc
namespace GlobalTheory.Alc
end GlobalTheory.Alc


