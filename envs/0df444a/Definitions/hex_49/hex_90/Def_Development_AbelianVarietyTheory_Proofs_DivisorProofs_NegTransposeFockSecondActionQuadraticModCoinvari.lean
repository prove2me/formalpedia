-- Prove2me | Definitions.hex_49.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegTransposeFockSecondActionQuadraticModCoinvari
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegTransposeFockSecondActionQuadraticModCoinvari
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:28:03.746269+00:00
-- url     : https://prove2.me/theorems/49902464-a788-5b06-921f-0bb7fd2fdaae
-- title:
--   Neg Transpose Fock Second Action Quadratic Mod Coinvari
-- statement:
--   Definitions and structural lemmas for Neg Transpose Fock Second Action Quadratic Mod Coinvari, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegTransposeFockSecondActionQuadraticModCoinvari.lean

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
noncomputable section
namespace GlobalTheory.HoweR.QuadT
section Abstract
variable {A ι κ : Type} [Ring A] [Algebra ℂ A] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (u l : ι → κ → A)
end Abstract
end GlobalTheory.HoweR.QuadT
namespace GlobalTheory.HoweR.QuadT
section Main
variable {V ι κ : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] (u l : ι → κ → Module.End ℂ V) (E : ι → ι → Module.End ℂ V) (G : κ → κ → Module.End ℂ V)
end Main
end GlobalTheory.HoweR.QuadT
namespace GlobalTheory.HoweR.QuadT
end GlobalTheory.HoweR.QuadT


