-- Prove2me | Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T13:33:46.976164+00:00
-- url     : https://prove2.me/theorems/f75a5069-55e5-52e8-8e10-bc8db71217e6
-- title:
--   Det SNe Zero
-- statement:
--   Definitions and structural lemmas for Det SNe Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetSNeZero.lean

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_60.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBilinearFischerPairingMatrixEntryPolynomia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
namespace GlobalTheory.CharPair
variable (P Q R S : ℕ)
abbrev Mdl : Type := MvPolynomial (Fin P × Fin Q) ℂ
def mR (a : Fin P) (b : Fin Q) : Pol P Q R 0 :=
  ∑ c : Fin R, X (Sum.inl a, Sum.inl c) * X (Sum.inr b, Sum.inl c)
def mS (a : Fin P) (b : Fin Q) : Pol P Q 0 S :=
  ∑ c : Fin S, X (Sum.inl a, Sum.inr c) * X (Sum.inr b, Sum.inr c)
def detR (h : P ≤ R) : Pol P Q R 0 :=
  (Matrix.of fun a c : Fin P => (X (Sum.inl a, Sum.inl (Fin.castLE h c)) : Pol P Q R 0)).det
def detS (h : Q ≤ S) : Pol P Q 0 S :=
  (Matrix.of fun b c : Fin Q => (X (Sum.inr b, Sum.inr (Fin.castLE h c)) : Pol P Q 0 S)).det
def embR (h : P ≤ R) (k : ℕ) : Mdl P Q →ₗ[ℂ] Pol P Q R 0 :=
  LinearMap.mulRight ℂ (detR P Q R h ^ k) ∘ₗ (aeval fun ab : Fin P × Fin Q => mR P Q R ab.1 ab.2).toLinearMap
def embS (h : Q ≤ S) (k' : ℕ) : Mdl P Q →ₗ[ℂ] Pol P Q 0 S :=
  LinearMap.mulRight ℂ (detS P Q S h ^ k') ∘ₗ (aeval fun ab : Fin P × Fin Q => mS P Q S ab.1 ab.2).toLinearMap
variable {P Q}
abbrev mulM (a : Fin P) (b : Fin Q) : Module.End ℂ (Mdl P Q) := LinearMap.mulLeft ℂ (X (a, b))
abbrev derM (a : Fin P) (b : Fin Q) : Module.End ℂ (Mdl P Q) := (pderiv (a, b)).toLinearMap
variable (P Q)
def opR (k : ℕ) : Ix P Q → Ix P Q → Module.End ℂ (Mdl P Q)
  | .inl a, .inr b => mulM a b
  | .inr b, .inl a => -(∑ a', ∑ b', mulM a' b' * derM a' b * derM a b' + ((R + k : ℕ) : ℂ) • derM a b)
  | .inl a, .inl a' => ∑ b, mulM a b * derM a' b + (if a = a' then (k : ℂ) + (R : ℂ) / 2 else 0) • 1
  | .inr b, .inr b' => -(∑ a, mulM a b' * derM a b) - (if b = b' then (R : ℂ) / 2 else 0) • 1
def opS (k' : ℕ) : Ix P Q → Ix P Q → Module.End ℂ (Mdl P Q)
  | .inl a, .inr b => -mulM a b
  | .inr b, .inl a => ∑ a', ∑ b', mulM a' b' * derM a' b * derM a b' + ((S + k' : ℕ) : ℂ) • derM a b
  | .inl a, .inl a' => -(∑ b, mulM a b * derM a' b) - (if a = a' then (S : ℂ) / 2 else 0) • 1
  | .inr b, .inr b' => ∑ a, mulM a b' * derM a b + (if b = b' then (k' : ℂ) + (S : ℂ) / 2 else 0) • 1
def actR (k : ℕ) : Mat P Q →ₗ[ℂ] Module.End ℂ (Mdl P Q) :=
  ∑ i, ∑ j, (Matrix.entryLinearMap ℂ ℂ i j).smulRight (opR P Q R k i j)
def actS (k' : ℕ) : Mat P Q →ₗ[ℂ] Module.End ℂ (Mdl P Q) :=
  ∑ i, ∑ j, (Matrix.entryLinearMap ℂ ℂ i j).smulRight (opS P Q S k' i j)
end GlobalTheory.CharPair
end


