-- Prove2me | Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:51:16.652021+00:00
-- url     : https://prove2.me/theorems/cf8dc9a4-fe33-42e1-a1f8-812d8c45caef
-- title:
--   Leaf Ord Inf Hom Pf
-- statement:
--   Definitions and structural lemmas for Leaf Ord Inf Hom Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOrdInfHomPf.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace LateralTheory.E.E4
open Polynomial
def LeafOrdInfLocal : Prop := ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B]
  [Algebra k B] [Algebra.FiniteType k B] (g : Polynomial k →ₐ[k] B), Function.Injective g → g.Finite →
  ∃ (n : ℕ) (φ : Bˣ →* Multiplicative (Fin n → ℤ)), ∀ u : Bˣ, φ u = 1 →
    ∃ h : Polynomial k, h.eval 0 ≠ 0 ∧
    IsIntegral (Algebra.adjoin k {(algebraMap B (FractionRing B) (g Polynomial.X))⁻¹,
        (Polynomial.aeval (algebraMap B (FractionRing B) (g Polynomial.X))⁻¹ h)⁻¹})
      (algebraMap B (FractionRing B) (u : B))
def LeafLocGlobInf : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (t : L), Transcendental k t →
  ∀ (x : L) (h : Polynomial k), h.eval 0 ≠ 0 → IsIntegral (Algebra.adjoin k {t}) x →
  IsIntegral (Algebra.adjoin k {t⁻¹, (Polynomial.aeval t⁻¹ h)⁻¹}) x → IsIntegral (Algebra.adjoin k {t⁻¹}) x
open Polynomial
def lgiDen {k L : Type} [Field k] [Field L] [Algebra k L] (R : Subalgebra k L) (c : L) (hc : c ∈ R) :
    Subalgebra k L where
  carrier := {y | ∃ m : ℕ, c ^ m * y ∈ R}
  mul_mem' := by
    rintro y z ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have : c ^ (m + n) * (y * z) = (c ^ m * y) * (c ^ n * z) := by ring
    rw [this]; exact R.mul_mem hm hn
  add_mem' := by
    rintro y z ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have : c ^ (m + n) * (y + z) = c ^ n * (c ^ m * y) + c ^ m * (c ^ n * z) := by ring
    rw [this]; exact R.add_mem (R.mul_mem (R.pow_mem hc _) hm) (R.mul_mem (R.pow_mem hc _) hn)
  algebraMap_mem' := fun a => ⟨0, by simpa using R.algebraMap_mem a⟩
end LateralTheory.E.E4


