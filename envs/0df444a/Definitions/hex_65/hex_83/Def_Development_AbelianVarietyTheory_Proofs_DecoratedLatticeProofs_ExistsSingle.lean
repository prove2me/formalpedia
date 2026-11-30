-- Prove2me | Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:15:06.7166+00:00
-- url     : https://prove2.me/theorems/65839adc-ecf9-531a-afd1-d9d322a87407
-- title:
--   Exists Single
-- statement:
--   Definitions and structural lemmas for Exists Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSingle.lean

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV
namespace GlobalTheory.LevNorm
def edgeVal {k : Type} [CommRing k] {n : ℕ} (ρ κ : ℕ) (a : Fin n → Fin n → k) (M : GL (Fin n) k) : k :=
  ∑ i, ∑ j, if symEdge ρ κ i j then a i j * (M : Matrix (Fin n) (Fin n) k) i j else 0
def midDiag {k : Type} [CommRing k] (n ρ κ : ℕ) (s c : k) : Matrix (Fin n) (Fin n) k :=
  Matrix.diagonal fun i => if ρ ≤ i.val ∧ i.val < ρ + κ then c else s
def IsScal {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (m : GL (Fin n) K) : Prop :=
  ∃ (c : Kˣ) (x : GL (Fin n) O), (m : Matrix (Fin n) (Fin n) K) = (c : K) • ((bc O.subtype x : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
structure PlaceSys (A : Type) [CommRing A] (S : Subring A) (P : Type) (k : P → Type) [∀ Q, Field (k Q)]
    (r : ∀ Q, S →+* k Q) : Type 1 where

  K : P → Type
  [fK : ∀ Q, Field (K Q)]

  O : ∀ Q, ValuationSubring (K Q)

  p : ∀ Q, A →+* K Q

  e : P → A
  surj : ∀ Q, Function.Surjective (p Q)
  e_self : ∀ Q, p Q (e Q) = 1
  e_ne : ∀ Q Q', Q' ≠ Q → p Q' (e Q) = 0
  ext : ∀ a, (∀ Q, p Q a = 0) → a = 0
  int : ∀ a, a ∈ S ↔ ∀ Q, p Q a ∈ O Q
  fin : ∀ a, {Q | p Q a ∉ O Q}.Finite
  r_surj : ∀ Q, Function.Surjective (r Q)
  r_ker : ∀ Q (s : S), r Q s = 0 ↔ (O Q).valuation (p Q s) < 1
attribute [instance] PlaceSys.fK
namespace PlaceSys
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q}
  (Z : PlaceSys A S P k r)
def pO (Q : P) : S →+* Z.O Q :=
  ((Z.p Q).comp S.subtype).codRestrict (Z.O Q) fun s => (Z.int _).1 s.2 Q
variable {σ : A →+* A}
end PlaceSys
end GlobalTheory.LevNorm
end


