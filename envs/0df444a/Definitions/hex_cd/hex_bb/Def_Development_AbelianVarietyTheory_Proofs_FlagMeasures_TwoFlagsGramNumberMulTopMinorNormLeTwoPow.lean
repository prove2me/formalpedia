-- Prove2me | Definitions.hex_cd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPow
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:47:13.176841+00:00
-- url     : https://prove2.me/theorems/cdbb46b9-7a89-449b-b0ee-37a64b5243a0
-- title:
--   Two Flags Gram Number Mul Top Minor Norm Le Two Pow
-- statement:
--   Definitions and structural lemmas for Two Flags Gram Number Mul Top Minor Norm Le Two Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberMulTopMinorNormLeTwoPow.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.Amp.LemA
section General
variable {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
end General
variable {k r : ℕ}
def Zm (k r : ℕ) (γ : Mat k r) : Matrix (Fin r) (Fin r) ℂ := fun a b =>
  herm (Hpk k r) (γ *ᵥ bvec (eI k r b)) (bvec (eI k r a))
end GlobalTheory.Amp.LemA


