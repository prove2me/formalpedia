-- Prove2me | Definitions.hex_dc.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectedSystemTrR
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectedSystemTrR
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:23:35.506387+00:00
-- url     : https://prove2.me/theorems/dca391bb-53cd-5282-af88-bc558dde2b8c
-- title:
--   Directed System Tr R
-- statement:
--   Definitions and structural lemmas for Directed System Tr R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DirectedSystemTrR.lean

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.ColimEx
variable {A : Type} [CommRing A] {G : ℕ → Type} [∀ n, CommRing (G n)] [∀ n, Algebra A (G n)]
  (f : ∀ n, G n →ₐ[A] G (n + 1))
def trA (i j : ℕ) (h : i ≤ j) : G i →ₐ[A] G j :=
  Nat.leRecOn (C := fun k => G i →ₐ[A] G k) h (fun {k} g => (f k).comp g) (AlgHom.id A (G i))
theorem trA_self (i : ℕ) (h : i ≤ i) : trA f i i h = AlgHom.id A (G i) :=
  Nat.leRecOn_self (C := fun k => G i →ₐ[A] G k) _
theorem trA_succ (i k : ℕ) (h : i ≤ k) (h2 : i ≤ k + 1) :
    trA f i (k + 1) h2 = (f k).comp (trA f i k h) :=
  Nat.leRecOn_succ (C := fun k => G i →ₐ[A] G k) h _
theorem trA_trans (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (x : G i) :
    trA f j k hjk (trA f i j hij x) = trA f i k (hij.trans hjk) x := by
  induction k, hjk using Nat.le_induction with
  | base => rw [trA_self]; rfl
  | succ k hjk ih =>
    rw [trA_succ f j k hjk, trA_succ f i k (hij.trans hjk)]
    simp only [AlgHom.comp_apply, ih]
def trR (i j : ℕ) (h : i ≤ j) : G i →+* G j := (trA f i j h).toRingHom
instance directedSystem_trR : DirectedSystem G fun i j h => trR f i j h where
  map_self i x := by simp [trR, trA_self]
  map_map k j i hij hjk x := trA_trans f i j k hij hjk x
abbrev Lim := Ring.DirectLimit G fun i j h => trR f i j h
instance : Algebra A (Lim f) :=
  ((Ring.DirectLimit.of G (fun i j h => trR f i j h) 0).comp (algebraMap A (G 0))).toAlgebra
def ι (n : ℕ) : G n →ₐ[A] Lim f :=
  { Ring.DirectLimit.of G (fun i j h => trR f i j h) n with
    commutes' := fun a => by
      show Ring.DirectLimit.of G (fun i j h => trR f i j h) n (algebraMap A (G n) a) =
        Ring.DirectLimit.of G (fun i j h => trR f i j h) 0 (algebraMap A (G 0) a)
      rw [← Ring.DirectLimit.of_f (G := G) (f := fun i j h => trR f i j h) (Nat.zero_le n)
        (algebraMap A (G 0) a)]
      simp [trR] }
end GlobalTheory.CompanionTheory.ColimEx


