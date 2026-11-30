-- Prove2me | Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:07:08.652981+00:00
-- url     : https://prove2.me/theorems/2a0faf42-5832-5b3e-b55f-51462a433851
-- title:
--   One Mem Band
-- statement:
--   Definitions and structural lemmas for One Mem Band, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMemBand.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep
namespace GlobalTheory.HCF
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
def absDetA (g : GA E a) : ℝ :=
  GroundTheory.Automorphic.Reduction.adeleAbs ((Matrix.GeneralLinearGroup.det g : (Ad E)ˣ) : Ad E)
variable (E a) in

def band : Set (GA E a) := {g | 1 ≤ absDetA g ∧ absDetA g ≤ 2}
end GlobalTheory.HCF
end


