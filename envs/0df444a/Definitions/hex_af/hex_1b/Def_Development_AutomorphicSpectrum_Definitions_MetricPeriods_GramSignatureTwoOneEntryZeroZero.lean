-- Prove2me | Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
-- name    : Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T08:58:45.005739+00:00
-- url     : https://prove2.me/theorems/af1b68f2-c1d9-49cf-afa7-1026c5f5067b
-- title:
--   Gram Signature Two One Entry Zero Zero
-- statement:
--   Definitions and structural lemmas for Gram Signature Two One Entry Zero Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.Model
open Matrix
open scoped ComplexOrder
instance uniq1 : Unique {a : Fin 2 // (a : ℕ) < 1} where
  default := ⟨0, by simp⟩
  uniq := by rintro ⟨a, ha⟩; apply Subtype.ext; apply Fin.ext; simp only [Fin.val_zero]; omega
def eqv2 : {a : Fin 2 // (a : ℕ) < 2} ≃ Fin 2 := Equiv.subtypeUnivEquiv (fun a => a.2)
end GlobalTheory.CompanionTheory.Ar.PB.Model


