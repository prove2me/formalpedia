-- Prove2me | Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:20:18.677565+00:00
-- url     : https://prove2.me/theorems/86ac8d87-7c7f-4c24-a3ab-0825e54af852
-- title:
--   Summable Exp Neg L1 Norm
-- statement:
--   Definitions and structural lemmas for Summable Exp Neg L1 Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableExpNegL1Norm.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Real
noncomputable section
namespace GlobalTheory.TauPeriod
def ex {g : ℕ} (n : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  cexp (2 * π * I * ∑ i, (n i : ℂ) * z i)
def cf {g : ℕ} (f : (Fin g → ℂ) → ℂ) (n : Fin g → ℤ) : ℂ :=
  ∫ x in Set.Icc (0 : Fin g → ℝ) 1,
    f (fun i => (x i : ℂ)) * cexp (-(2 * π * I) * ∑ i, (n i : ℂ) * (x i : ℂ))
def l1 {g : ℕ} (n : Fin g → ℤ) : ℝ := ∑ i, |(n i : ℝ)|
end GlobalTheory.TauPeriod


