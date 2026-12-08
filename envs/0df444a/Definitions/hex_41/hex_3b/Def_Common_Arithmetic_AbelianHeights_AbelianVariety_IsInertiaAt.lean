-- Prove2me | Definitions.hex_41.hex_3b.Def_Common_Arithmetic_AbelianHeights_AbelianVariety_IsInertiaAt
-- name    : Common_Arithmetic_AbelianHeights_AbelianVariety_IsInertiaAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:26.116633+00:00
-- url     : https://prove2.me/theorems/413bc52b-98c7-564b-b21f-bcbce6ca5feb
-- title:
--   Inertia element at a prime
-- statement:
--   A predicate on an automorphism of the algebraic closure of the rationals and a prime of a number field. It holds when, for some embedding into the $p$-adic closure over that prime, the automorphism acts trivially modulo the maximal ideal.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:116 (identical copy shared by HeightConjecture.lean, LangSilvermanConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]
section NumberField
variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

def IsInertiaAt (w : HeightOneSpectrum (𝓞 K)) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicClosure ℚ →+* PadicAlgCl p),
    (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1) ∧
    ∀ z, ‖e z‖ ≤ 1 → ‖e (γ z - z)‖ < 1


