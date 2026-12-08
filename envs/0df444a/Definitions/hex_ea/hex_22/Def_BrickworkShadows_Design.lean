-- Prove2me | Definitions.hex_ea.hex_22.Def_BrickworkShadows_Design
-- name    : BrickworkShadows_Design
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:55.484587+00:00
-- url     : https://prove2.me/theorems/ea228e36-9875-5cb1-acf8-740ff6bd7515
-- title:
--   Unitary $t$-designs on $U(4)$
-- statement:
--   A probability measure $\nu$ on $U(4)$ is a unitary $t$-design if $\int d\nu(U)\,U^{\otimes t}AU^{\dagger\otimes t}=\int d\mu_{\mathrm{Haar}}(U)\,U^{\otimes t}AU^{\dagger\otimes t}$ for every operator $A$ on $(\mathbb C^4)^{\otimes t}$ (Eq. (44)). The Haar measure is a $t$-design for every $t$.
-- source:
--   arXiv:2211.09835v2, App. A, Eq. (44), p. 16

import Mathlib
import Definitions.hex_21.hex_9d.Def_BrickworkShadows_Circuit

/-!
# Unitary `t`-designs on `U(4)`

Arienzo, Heinrich, Roth, Kliesch, arXiv:2211.09835v2, App. A, Eq. (44), p. 16.

A probability measure `ν` on `U(4)` is a unitary `t`-design if it reproduces the Haar averages of
degree `t`: `∫ dν(U) U^{⊗t} A U^{†⊗t} = ∫ dμ_Haar(U) U^{⊗t} A U^{†⊗t}` for every operator `A` on
`(ℂ⁴)^{⊗t}` (Eq. (44)). Here `U^{⊗t}` is the matrix indexed by `Fin t → Fin 2 × Fin 2` with entries
`∏_m U(a_m, b_m)`, and the equality is entrywise. The Haar measure itself is a `t`-design for every
`t`, so the class is not empty.
-/

open MeasureTheory Matrix

namespace BrickworkShadows

/-- The tensor power `U^{⊗t}` of a two-qubit operator. -/
def tensorPow (t : ℕ) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin t → Fin 2 × Fin 2) (Fin t → Fin 2 × Fin 2) ℂ :=
  fun a b => ∏ m, U (a m) (b m)

/-- `ν` is a unitary `t`-design on `U(4)` (Eq. (44)). -/
def IsUnitaryDesign (t : ℕ) (ν : Measure U4) : Prop :=
  ∀ (A : Matrix (Fin t → Fin 2 × Fin 2) (Fin t → Fin 2 × Fin 2) ℂ) (a b : Fin t → Fin 2 × Fin 2),
    ∫ U, (tensorPow t (U : Matrix _ _ ℂ) * A * (tensorPow t (U : Matrix _ _ ℂ))ᴴ) a b ∂ν =
      ∫ U, (tensorPow t (U : Matrix _ _ ℂ) * A * (tensorPow t (U : Matrix _ _ ℂ))ᴴ) a b ∂haarU4

end BrickworkShadows


