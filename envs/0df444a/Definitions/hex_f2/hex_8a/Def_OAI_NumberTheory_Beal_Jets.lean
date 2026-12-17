-- Prove2me | Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets
-- name    : OAI_NumberTheory_Beal_Jets
-- status  : Definition
-- author  : @Tariolle
-- created : 2026-12-17T00:26:17.301724+00:00
-- url     : https://prove2.me/theorems/f28acbfa-3a77-534b-9991-8d1c0d7ec8c3
-- title:
--   p-adic jets: approximate derivations and jet bounds
-- statement:
--   Fix a prime $p$ and write $\overline{\mathbb Q}_p$ for an algebraic closure of $\mathbb Q_p$ and $\mathbb C_p$ for its completion. A **jet** is a map $D:\overline{\mathbb Q}_p\to\mathbb C_p$ that is an approximate derivation:
--
--   $$\|D(x+y)-Dx-Dy\|\le\max(\|x\|,\|y\|),\qquad \|D(xy)-x\,Dy-y\,Dx\|\le\|x\|\,\|y\|.$$
--
--   Valuations are measured in units of $p$: $x$ has valuation at least $c$ when $\|x\|\le p^{-c}$, and exactly $c$ when $\|x\|=p^{-c}$. A **jet bound** $(c,d)$ for $x$ says that $x$ has valuation at least $c$ and that $Dx$ has valuation at least $d$ for every jet $D$; an **exact jet bound** additionally requires the valuation of $x$ to be exactly $c$.
--
--   Jet bounds are the local currency of the cyclic method: they record simultaneously how close an algebraic number is to a target and how stable that closeness is under approximate derivations.
-- source:
--   https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Jets.lean

import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable (p : ℕ) [Fact p.Prime]

/-- An approximate derivation. -/
structure Jet where
  D : PadicAlgCl p → ℂ_[p]
  add (x y : PadicAlgCl p) : ‖D (x + y) - D x - D y‖ ≤ max ‖x‖ ‖y‖
  mul (x y : PadicAlgCl p) : ‖D (x * y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖

/-- The ordinary valuation is bounded below, in units of primes. -/
def VBound {E : Type*} [Norm E] (x : E) (c : ℝ) : Prop := ‖x‖ ≤ (p : ℝ) ^ (-c)

/-- The ordinary valuation equals this value, in units of primes. -/
def VExact {E : Type*} [Norm E] (x : E) (c : ℝ) : Prop := ‖x‖ = (p : ℝ) ^ (-c)

variable {p}

/-- Jet estimates. -/
structure JBound (x : PadicAlgCl p) (c d : ℝ) : Prop where
  val : VBound p x c
  der (j : Jet p) : VBound p (j.D x) d

/-- Jet estimates where ordinary valuation is exact. -/
structure JExact (x : PadicAlgCl p) (c d : ℝ) : Prop where
  val : VExact p x c
  der (j : Jet p) : VBound p (j.D x) d

end OAI.NumberTheory.Beal


