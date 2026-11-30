-- Prove2me | Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
-- name    : Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:09:51.115487+00:00
-- url     : https://prove2.me/theorems/659b1c20-aa6f-4fb8-9381-04ec4b695ac9
-- title:
--   Slope Estimate Of Lemma BSlope Line
-- statement:
--   Definitions and structural lemmas for Slope Estimate Of Lemma BSlope Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
section marg
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
open Classical in

def margC (φ : β → α) (T : α → Finset ℤ) : ℕ := ∏ t, (if ∃ i, φ i = t then 1 else (T t).card)
end marg
def phi (D : D7) (p : ℕ) (t0 : HH D) : Fin (addOrderOf (hP D p)) → HH D := fun i => t0 + (i : ℕ) • hP D p
structure NumMean (D : D7) (L : SizeData₂ D) (K : Consts) (Cm : ℝ) : Prop where

  kII : K.kII * (rG L.sc : ℝ) ^ 2 * (D.R.k : ℝ) * L.sc.x ^ (-Scale.A) ≤ L.sc.x ^ (-12 : ℝ)

  kI : Cm * (N1 L.sc : ℝ) / L.sc.x ^ (Scale.A / 2) ≤ L.sc.x ^ (-12 : ℝ)

  second_level_lt_good_bound : L2 D L.sc < goodU L.sc.delta1

  Gp : 3 * (Gp L.sc : ℝ) ≤ L.sc.x ^ (L.sc.eps / 4)

  winA : 1 ≤ L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2))

  winB : 1 ≤ Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc * L.sc.b' / D.R.k

  tot : (L.sc.x ^ L.sc.eps + 1) * (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ) *
    (L.sc.x ^ (L.sc.eps / 3) * (2 + L.sc.x ^ (L.sc.eps / 3))) ≤ L.sc.x ^ (-9 : ℝ) / 4
def RestHypI (X : Inst D L) (K : Consts) : Prop :=
  ∀ p, Cand D L K p → L.sc.p0 D.R.k ≤ (p : ℝ) → ∀ t0 ∈ goodReps X p,
    HypI D L K p (addOrderOf (hP D p)) (topsPos D p t0).card
end Formalism.MainNotions.AuxBlock8.Pf
end


