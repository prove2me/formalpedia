-- Prove2me | Definitions.hex_58.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DetLowUni
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DetLowUni
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:29:48.922308+00:00
-- url     : https://prove2.me/theorems/58d0d607-e873-4152-8eb2-8553ff746944
-- title:
--   Det Low Uni
-- statement:
--   Definitions and structural lemmas for Det Low Uni, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/DetLowUni.lean

import Mathlib
import Definitions.hex_e7.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace PI.UnitaryGroupMassFormula.HwConjInf
def LowUni {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) : Prop := by
  first | exact @Bl.FirstLemmaN.goal1 n L | exact @Bl.FirstLemmaN.goal1 n | exact @Bl.FirstLemmaN.goal1
def UpTri {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, j < i → U i j = 0
def blk {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (col row : Fin n → ℂ) (e : ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => Fin.lastCases (Fin.lastCases e row j) (fun i' => Fin.lastCases (col i') (fun j' => P i' j') j) i
end PI.UnitaryGroupMassFormula.HwConjInf


