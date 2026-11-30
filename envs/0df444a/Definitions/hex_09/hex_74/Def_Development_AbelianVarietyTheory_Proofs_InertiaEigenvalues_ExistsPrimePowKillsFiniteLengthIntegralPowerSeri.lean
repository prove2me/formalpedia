-- Prove2me | Definitions.hex_09.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowKillsFiniteLengthIntegralPowerSeri
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowKillsFiniteLengthIntegralPowerSeri
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T13:15:23.392904+00:00
-- url     : https://prove2.me/theorems/0974644f-5f1c-4a3e-a73f-700bce30e5e9
-- title:
--   Exists Prime Pow Kills Finite Length Integral Power Seri
-- statement:
--   Definitions and structural lemmas for Exists Prime Pow Kills Finite Length Integral Power Seri, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowKillsFiniteLengthIntegralPowerSeri.lean

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
namespace GlobalTheory.PowKill
section
variable {O : Type} [CommRing O] (l : ℕ) [Fact l.Prime]
end
end GlobalTheory.PowKill


