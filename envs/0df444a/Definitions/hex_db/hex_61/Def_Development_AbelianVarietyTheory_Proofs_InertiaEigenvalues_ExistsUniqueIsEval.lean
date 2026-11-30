-- Prove2me | Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:45:37.984993+00:00
-- url     : https://prove2.me/theorems/db61115e-ca09-4d79-8963-a8157aea685d
-- title:
--   Exists Unique Is Eval
-- statement:
--   Definitions and structural lemmas for Exists Unique Is Eval, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
def Tends (i : C →+* B) (s : ℕ → B) (y : B) : Prop :=
  ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ z : C, s n - y = i ((p : C) ^ r * z)
def OnDisc (a : A →+* K) (L : PowerSeries K) : Prop :=
  ∀ M : ℕ, 0 < M → ∃ D : ℕ, ∀ k : ℕ, ∃ b : A, (p : K) ^ (D + k / M) * coeff k L = a b
noncomputable def psum (κ : K →+* B) (L : PowerSeries K) (x : B) (n : ℕ) : B :=
  ∑ k ∈ range n, κ (coeff k L) * x ^ k
def IsEval (i : C →+* B) (κ : K →+* B) (L : PowerSeries K) (x y : B) : Prop := Tends p i (psum κ L x) y
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}
theorem Tends.map (ψ : B →+* B') (hψ : ∀ z, ∃ z', ψ (i z) = i' z') {s : ℕ → B} {y : B}
    (h : Tends p i s y) : Tends p i' (fun n => ψ (s n)) (ψ y) := fun r =>
  (h r).imp fun N hN n hn => by
    obtain ⟨z, hz⟩ := hN n hn
    obtain ⟨z', hz'⟩ := hψ z
    exact ⟨z', by simp only [← map_sub, hz, map_mul, map_pow, map_natCast, hz']⟩
theorem IsEval.map {K' : Type*} [CommRing K'] {κ' : K' →+* B'} (ψ : B →+* B') (τ : K →+* K')
    (hψ : ∀ z, ∃ z', ψ (i z) = i' z') (hκ : ∀ c, ψ (κ c) = κ' (τ c)) {L : PowerSeries K} {x y : B}
    (h : IsEval p i κ L x y) : IsEval p i' κ' (PowerSeries.map τ L) (ψ x) (ψ y) := by
  have := Tends.map ψ hψ h
  intro r
  simpa only [psum, map_sum, map_mul, map_pow, hκ, coeff_map] using this r
end GlobalTheory.DiscEval


