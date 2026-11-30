-- Prove2me | Definitions.hex_c8.hex_78.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfLocalPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafOrdInfLocalPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:08:36.971397+00:00
-- url     : https://prove2.me/theorems/c878191d-a280-4457-b340-91786d2b29d7
-- title:
--   Leaf Ord Inf Local Pf
-- statement:
--   Definitions and structural lemmas for Leaf Ord Inf Local Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOrdInfLocalPf.lean

import Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf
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
def LeafFinInf : Prop := ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B]
  [Algebra k B] [Algebra.FiniteType k B] (g : Polynomial k →ₐ[k] B), Function.Injective g → g.Finite →
  Transcendental k (algebraMap B (FractionRing B) (g Polynomial.X))⁻¹ ∧
  FiniteDimensional (IntermediateField.adjoin k {(algebraMap B (FractionRing B) (g Polynomial.X))⁻¹}) (FractionRing B)
def LeafFinVal : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (s : L), Transcendental k s →
  FiniteDimensional (IntermediateField.adjoin k {s}) L →
  ∃ (n : ℕ) (φ : Lˣ →* Multiplicative (Fin n → ℤ)), ∀ x : Lˣ, φ x = 1 →
    ∃ (d : ℕ) (a b : ℕ → Polynomial k), (∀ i, (b i).eval 0 ≠ 0) ∧
      (x : L) ^ d + ∑ i ∈ Finset.range d, (aeval s (a i) / aeval s (b i)) * (x : L) ^ i = 0
def LeafClearDen : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (s : L), Transcendental k s →
  ∀ (x : L) (d : ℕ) (a b : ℕ → Polynomial k), (∀ i, (b i).eval 0 ≠ 0) →
    x ^ d + ∑ i ∈ Finset.range d, (aeval s (a i) / aeval s (b i)) * x ^ i = 0 →
    ∃ h : Polynomial k, h.eval 0 ≠ 0 ∧ IsIntegral (Algebra.adjoin k {s, (aeval s h)⁻¹}) x
end LateralTheory.E.E4


