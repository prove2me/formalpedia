-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.HCD.mem_NV_Tl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:43:16.537402+00:00
-- url     : https://prove2.me/submissions/0047672d-7dfd-4067-aa29-f47951c4af6d

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.HCD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {lev : Fin n → ℕ}
  {E1 E2 : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.CompanionTheory.PairMult.HCD
theorem _root_.solution {l : Lt n} (h : inUL lev l) (w : V) : Tl E1 E2 l w ∈ NV lev E1 E2 :=
  Submodule.subset_span ⟨l, w, h, rfl⟩
end GlobalTheory.CompanionTheory.PairMult.HCD
