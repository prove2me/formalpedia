-- Prove2me | Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T03:33:21.239416+00:00
-- url     : https://prove2.me/theorems/cb7034e2-e0ac-46d1-8e80-7832b4d5ad98
-- title:
--   Of Roots
-- statement:
--   Definitions and structural lemmas for Of Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/OfRoots.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace GlobalTheory.LoopV
open NumberField Matrix Formalism.MainNotions.S
variable {K : Type} [Field K] {N : ℕ}
def StrUp (x : Matrix (Fin N) (Fin N) K) : Prop := ∀ i j, j ≤ i → x i j = 0
def StrLo (x : Matrix (Fin N) (Fin N) K) : Prop := ∀ i j, i ≤ j → x i j = 0
def expT (x : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K :=
  ∑ i ∈ Finset.range N, ((i.factorial : K)⁻¹) • x ^ i
def stabU (Z : Matrix (Fin N) (Fin N) K) : Set (Matrix (Fin N) (Fin N) K) :=
  {a | IsUpUni a ∧ IsLoUni (Z * a * Z⁻¹)}
def lieU (Z : Matrix (Fin N) (Fin N) K) : Set (Matrix (Fin N) (Fin N) K) :=
  {x | StrUp x ∧ StrLo (Z * x * Z.adjugate)}
def roots (w : Matrix (Fin N) (Fin N) K) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun q => q.1 < q.2 ∧ ∃ i j, j < i ∧ w i q.1 ≠ 0 ∧ w j q.2 ≠ 0
def ofRoots (R : Finset (Fin N × Fin N)) (c : R → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if h : (i, j) ∈ R then c ⟨(i, j), h⟩ else if i = j then 1 else 0
def EntIn [NumberField K] (I : Ideal (𝓞 K)) (x : Matrix (Fin N) (Fin N) K) : Prop :=
  ∀ i j, ∃ o ∈ I, ((o : 𝓞 K) : K) = x i j
end GlobalTheory.LoopV
end


