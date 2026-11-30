-- Prove2me | Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:01:57.628736+00:00
-- url     : https://prove2.me/theorems/1ef6b836-7dac-56b1-955e-d378c2a618c9
-- title:
--   Sum Coeff Window Crossing Fiber Point
-- statement:
--   Definitions and structural lemmas for Sum Coeff Window Crossing Fiber Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve GlobalTheory.FlagFormDeg Formalism.DegreeFormula
namespace GlobalTheory.FlagCurveCore
section General
variable {σ β : Type} [DecidableEq σ] [DecidableEq β]
def splitAt (z : σ) : MvPolynomial σ ℝ →ₐ[ℝ] Polynomial (MvPolynomial σ ℝ) :=
  aeval fun y => if y = z then Polynomial.X else Polynomial.C (X y)
def coProd {E R : Type} [DecidableEq E] [CommRing R] (A : Finset E) (f : E → R) : R :=
  ∑ p ∈ A, ∏ q ∈ A.erase p, f q
def chPairs (blk : σ → β) (pos : σ → ℕ) (s : Finset σ) : Finset (σ × σ) :=
  (s ×ˢ s).filter fun p => blk p.1 = blk p.2 ∧ pos p.1 < pos p.2
def dif (p : σ × σ) : MvPolynomial σ ℝ := X p.1 - X p.2
def chExp (blk : σ → β) (pos : σ → ℕ) (s : Finset σ) : σ →₀ ℕ := ∑ p ∈ chPairs blk pos s, Finsupp.single p.1 1
end General
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
def blkOf (j : ℕ) (x : ι × Fin N) : ι × Bool := (x.1, decide ((x.2 : ℕ) < j))
def ends : ι × Fin N × Fin N ↪ (ι × Fin N) × (ι × Fin N) :=
  ⟨fun e => ((e.1, e.2.1), (e.1, e.2.2)), fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2.2)⟩
def wt (N j : ℕ) (b : ι × Bool) : ℝ := if b.2 then (N : ℝ) - j else -j
end GlobalTheory.FlagCurveCore


