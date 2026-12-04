-- Prove2me | Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T13:57:38.674144+00:00
-- url     : https://prove2.me/theorems/d05c279f-2be5-5900-80b6-ddeebe797f95
-- title:
--   Restr Of Not Mem
-- statement:
--   Definitions and structural lemmas for Restr Of Not Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrOfNotMem.lean

import Mathlib
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL GlobalTheory.FlagMeas GlobalTheory.RealInd
namespace GlobalTheory.RealInd.Stages
variable {n a b : ℕ} {ε : Fin n → Bool}
def restr {U : Type} [Zero U] (M : Subgroup (UJ ε)) (F : UJ ε → U) (g : UJ ε) : UJ ε → U :=
  (M : Set (UJ ε)).indicator fun m => F (m * g)
open Classical in

def stageFun {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] (M : Subgroup (UJ ε))
    (Fsp : Submodule ℂ (UJ ε → U)) (ι : Fsp →ₗ[ℂ] V) (F : UJ ε → U) (g : UJ ε) : V :=
  if h : restr M F g ∈ Fsp then ι ⟨_, h⟩ else 0
def blockMean (j : Fin a → ℕ) (β : Fin b → Fin a) (y : Fin b → ℝ) (i : Fin a) : ℝ :=
  (∑ l with β l = i, y l) / j i
def stageS (j : Fin a → ℕ) (β : Fin b → Fin a) (s : Fin a → ℂ) (y : Fin b → ℝ) : Fin b → ℂ :=
  fun l => s (β l) + Complex.I * ((y l - blockMean j β y (β l) : ℝ) : ℂ)
end GlobalTheory.RealInd.Stages
end


