-- Prove2me | Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:47:24.556993+00:00
-- url     : https://prove2.me/theorems/4af6b0f6-ea82-5354-a12b-925e9b45a15f
-- title:
--   Is Mult Of Fintype
-- statement:
--   Definitions and structural lemmas for Is Mult Of Fintype, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsMultOfFintype.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveMult
def gconv (g g' : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t, g t * g' (r - t)
variable {n : ℕ}
def KReg {V : Type} [NormedAddCommGroup V] (k : Mat n → V) : Prop :=
  ContinuousOn k (GLs n) ∧ ∃ R, ∀ y ∈ GLs n, R < lg y → k y = 0
section
variable [MeasurableSpace (G n)] (μ : Measure (G n)) (E : KMod n)
end
section Ops
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
noncomputable def EpowT (s : Bool) : ℕ → Fin n → Fin n → (Mat n → V) → (Mat n → V)
  | 0, a, b => fun f => if a = b then f else 0
  | m + 1, a, b => fun f => ∑ c, Eu s c a (EpowT s m c b f)
def gelT (s : Bool) (m : ℕ) (f : Mat n → V) : Mat n → V := ∑ a, EpowT s m a a f
end Ops
section Alg
variable {A : Type} [Ring A]
noncomputable def Epw (e : Fin n → Fin n → A) : ℕ → Fin n → Fin n → A
  | 0, a, b => if a = b then 1 else 0
  | m + 1, a, b => ∑ c, e a c * Epw e m c b
def trE (e : Fin n → Fin n → A) (m : ℕ) : A := ∑ a, Epw e m a a
noncomputable def bco (N : A) (τ : ℕ → A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => N * bco N τ m 0 - τ m
  | m + 1, j + 1 => bco N τ m j + N * bco N τ m (j + 1)
noncomputable def phiSeq (N : A) (τ : ℕ → A) (m : ℕ) : A :=
  τ m - ∑ j : Fin m, bco N τ m j * phiSeq N τ j
termination_by m
decreasing_by exact j.isLt
end Alg
def gser (c : Fin n → ℂ) : PowerSeries ℂ := PowerSeries.mk (GlobalTheory.Dec.gelfVal c)
end GlobalTheory.CompanionTheory.WaveMult


