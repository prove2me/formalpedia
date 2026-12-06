-- Prove2me | Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:50:44.378336+00:00
-- url     : https://prove2.me/theorems/c927d062-3534-5752-a3e4-333c7c0ab532
-- title:
--   Stable Twisted Orbital Integral Integral Norm Congruen
-- statement:
--   Definitions and structural lemmas for Stable Twisted Orbital Integral Integral Norm Congruen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableTwistedOrbitalIntegralIntegralNormCongruen.lean

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_3a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalProduct
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBallSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
namespace GlobalTheory.BCT.StTwLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def lev (n : ℕ) (w : Pl E) (k : ℕ) (y : GLw n w) : ℂ :=
  if y ∈ GlobalTheory.LFun.KGL w n ∧ nrmL n w y ∈ GlobalTheory.PrincCong.congSub w n k then 1 else 0
end GlobalTheory.BCT.StTwLevel
namespace GlobalTheory.BCT.StTwLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.BCT.StTwLevel


