-- Prove2me | Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceDarbouxCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceDarbouxCharacter
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:57:13.102704+00:00
-- url     : https://prove2.me/theorems/375d04e4-5747-5043-acf5-517df85888c7
-- title:
--   Doubled Space Darboux Character
-- statement:
--   Definitions and structural lemmas for Doubled Space Darboux Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceDarbouxCharacter.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.DiagLagrMove
open Matrix
section Witt
variable {K : Type} [Field K] {σ : K →+* K} {β : Type} [Fintype β] [DecidableEq β]
end Witt
end GlobalTheory.DiagLagrMove
namespace GlobalTheory.DiagLagrMove
open Matrix
section Witt2
variable {K : Type} [Field K] {σ : K →+* K}
end Witt2
end GlobalTheory.DiagLagrMove
namespace GlobalTheory.DiagLagrMove
open Matrix
section Rat
variable {F E : Type} [Field F] [Field E] [Algebra F E]
def lagCol {d d₁ : ℕ} (x : Fin d → E) (ι : Matrix (Fin d) (Fin d₁) E) : (Unit ⊕ Unit) ⊕ Fin d₁ → Fin d ⊕ Fin d → E
  | Sum.inl (Sum.inl _) => Sum.elim x 0
  | Sum.inl (Sum.inr _) => Sum.elim 0 x
  | Sum.inr k => Sum.elim (ι *ᵥ Pi.single k 1) (ι *ᵥ Pi.single k 1)
def lagDual {d d₁ : ℕ} (y : Fin d → E) (ι : Matrix (Fin d) (Fin d₁) E) (V : Matrix (Fin d₁) (Fin d₁) E) :
    (Unit ⊕ Unit) ⊕ Fin d₁ → Fin d ⊕ Fin d → E
  | Sum.inl (Sum.inl _) => Sum.elim y 0
  | Sum.inl (Sum.inr _) => Sum.elim 0 (-y)
  | Sum.inr k => Sum.elim (ι *ᵥ fun r => V r k) 0
end Rat
end GlobalTheory.DiagLagrMove
namespace GlobalTheory.DiagLagrMove
open Matrix
section Rat2
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end Rat2
end GlobalTheory.DiagLagrMove
namespace GlobalTheory.DiagLagrMove
open Matrix
end GlobalTheory.DiagLagrMove
namespace GlobalTheory.DiagLagrMove
open Matrix
end GlobalTheory.DiagLagrMove


