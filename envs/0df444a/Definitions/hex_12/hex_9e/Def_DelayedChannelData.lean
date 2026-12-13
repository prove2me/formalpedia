-- Prove2me | Definitions.hex_12.hex_9e.Def_DelayedChannelData
-- name    : DelayedChannelData
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T01:59:11.291343+00:00
-- url     : https://prove2.me/theorems/129e23e1-35cd-5d86-bae3-96215f4ab09a
-- title:
--   Rényi entropy, rational Choi data and mixtures of unitary channels
-- statement:
--   For a finite density matrix $\rho$, the Rényi entropy in bits is $\log_2\operatorname{rank}\rho$ at order zero, the von Neumann entropy in bits at order one, and $\log_2(\operatorname{Tr}\rho^\alpha)/(1-\alpha)$ at all other positive orders. A channel is mixed-unitary if its linear action on matrices is a finite convex combination of unitary conjugations. The Choi encoding specifies the real and imaginary parts of each entry of the unnormalized Choi matrix by rational numbers. A triple $(u,v,w)$ encodes $(u-v)/(w+1)$.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2, Eq. (1). Definitions on pp. 1–2.

import Definitions.hex_ca.hex_a2.Def_ECBase02
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy
open scoped NNReal

namespace Delayed

/-- Rényi entropy in bits, including the rank and von Neumann endpoints. -/
noncomputable def renyiBits {ι : Type} [Fintype ι] [DecidableEq ι]
    (α : ℝ≥0) (ρ : DensityMatrix ι) : ℝ :=
  if α = 0 then Scalar.log2 (ρ.matrix.rank : ℝ)
  else if α = 1 then ρ.vonNeumann / Real.log 2
  else Scalar.log2 (∑ i, ρ.weights i ^ (α : ℝ)) / (1 - (α : ℝ))

end Delayed

set_option autoImplicit false
open Nonadditivity.Channels

namespace Delayed

/-- Entry ((i,a),(j,b)) of the unnormalized Choi matrix. Each triple (u,v,w)
encodes the rational (u-v)/(w+1), separately for real and imaginary parts. -/
def encodesChoi {d f : ℕ} (T : KrausChannel (Fin d) (Fin d) (Fin f))
    (coeff : ℕ × ℕ × ℕ × ℕ → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Prop :=
  let rat := fun c : ℕ × ℕ × ℕ => ((c.1 : ℚ) - c.2.1) / ((c.2.2 : ℚ) + 1)
  ∀ i j a b : Fin d,
    let z := T.map (Matrix.single i j 1) a b
    let c := coeff (i.val, j.val, a.val, b.val)
    z.re = (rat c.1 : ℝ) ∧ z.im = (rat c.2 : ℝ)

end Delayed

set_option autoImplicit false
open Nonadditivity.Channels

namespace Delayed

/-- A finite convex combination of unitary conjugations as a map on all matrices. -/
def mixedUnitary {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : KrausChannel ι ι κ) : Prop :=
  ∃ (l : ℕ) (w : Fin l → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (U : Fin l → unitary (Matrix ι ι ℂ)),
    T.map = (KrausChannel.randomUnitary w hw hs U).map

end Delayed


