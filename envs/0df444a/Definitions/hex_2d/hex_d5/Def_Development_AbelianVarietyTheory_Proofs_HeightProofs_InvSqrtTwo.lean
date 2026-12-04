-- Prove2me | Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvSqrtTwo
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_InvSqrtTwo
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:56:09.303739+00:00
-- url     : https://prove2.me/theorems/2dd52216-b62e-5384-b6e3-50a61fe18955
-- title:
--   Inv Sqrt Two
-- statement:
--   Definitions and structural lemmas for Inv Sqrt Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/InvSqrtTwo.lean

import Mathlib
import Definitions.hex_a3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IterateOnePlusCasOfEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped InnerProductSpace
namespace GlobalTheory.TypeSum.CasBasis
variable {n : ℕ}
def pairs (ε : Fin n → Bool) (same : Bool) : List (Fin n × Fin n) :=
  (List.product (List.finRange n) (List.finRange n)).filter
    fun p => decide (p.1 < p.2) && ((ε p.1 == ε p.2) == same)
abbrev unitE (a b : Fin n) : Mx n := Matrix.single a b 1
abbrev invSqrtTwo : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
def kList (ε : Fin n → Bool) : List (Mx n) :=
  (List.finRange n).map (fun a => Complex.I • unitE a a) ++
    (pairs ε true).flatMap fun p =>
      [invSqrtTwo • (unitE p.1 p.2 - unitE p.2 p.1), (invSqrtTwo * Complex.I) • (unitE p.1 p.2 + unitE p.2 p.1)]
def pList (ε : Fin n → Bool) : List (Mx n) :=
  (pairs ε false).flatMap fun p =>
    [invSqrtTwo • (unitE p.1 p.2 + unitE p.2 p.1), (invSqrtTwo * Complex.I) • (unitE p.1 p.2 - unitE p.2 p.1)]
def kB (ε : Fin n → Bool) : Fin (kList ε).length → Mx n := (kList ε).get
def pB (ε : Fin n → Bool) : Fin (pList ε).length → Mx n := (pList ε).get
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def lapOne (ε : Fin n → Bool) (σ : Mx n → (H →L[ℂ] H)) (v : H) : H :=
  onePlusCas σ (kB ε) v - ∑ b, dRep σ (pB ε b) (dRep σ (pB ε b) v)
end GlobalTheory.TypeSum.CasBasis
end


