-- Prove2me | Definitions.hex_d0.hex_80.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LaurentCharacterLambda
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LaurentCharacterLambda
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:55:28.285882+00:00
-- url     : https://prove2.me/theorems/d0800b9f-3547-42c1-b7f8-4cb5d27dae3c
-- title:
--   Laurent Character Lambda
-- statement:
--   Definitions and structural lemmas for Laurent Character Lambda, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LaurentCharacterLambda.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.LaurentCharacterLambda.LqR :
    ℕ → Type :=
    fun (q : ℕ) ↦ LaurentPolynomial (Localization.Away (↑q : ℤ))
theorem UpperTheory.Reformulated.B.LaurentCharacterLambda.aux3 :
    ∀ {S : Type} [inst : CommRing S] (q : ℕ), IsUnit (↑q : S) → IsUnit ((Int.castRingHom S : ℤ → S) (↑q : ℤ)) := by
  intro S _ q hq
  rwa [map_natCast]
noncomputable def UpperTheory.Reformulated.B.LaurentCharacterLambda.lam :
    {S : Type} → [inst : CommRing S] → (q : ℕ) → IsUnit (↑q : S) → Localization.Away (↑q : ℤ) →+* S :=
    fun {S : Type} [CommRing S] (q : ℕ) (hq : IsUnit (↑q : S)) ↦
      IsLocalization.Away.lift (↑q : ℤ) (UpperTheory.Reformulated.B.LaurentCharacterLambda.aux3 q hq)
theorem UpperTheory.Reformulated.B.LaurentCharacterLambda.aux5 :
    ∀ (S : Type) [inst : CommRing S], LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1 : ℤ) = (1 : LaurentPolynomial S) := by
  intro S _
  rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
theorem UpperTheory.Reformulated.B.LaurentCharacterLambda.aux6 :
    ∀ (S : Type) [inst : CommRing S], LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T (1 : ℤ) = (1 : LaurentPolynomial S) := by
  intro S _
  rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
noncomputable def UpperTheory.Reformulated.B.LaurentCharacterLambda.tU :
    (S : Type) → [inst : CommRing S] → (LaurentPolynomial S)ˣ :=
    fun (S : Type) [CommRing S] ↦
      { val := LaurentPolynomial.T (1 : ℤ), inv := LaurentPolynomial.T (-1 : ℤ), val_inv := UpperTheory.Reformulated.B.LaurentCharacterLambda.aux5 S,
        inv_val := UpperTheory.Reformulated.B.LaurentCharacterLambda.aux6 S : (LaurentPolynomial S)ˣ }
noncomputable def UpperTheory.Reformulated.B.LaurentCharacterLambda.iot :
    {S : Type} → [inst : CommRing S] → (q : ℕ) → IsUnit (↑q : S) → UpperTheory.Reformulated.B.LaurentCharacterLambda.LqR q →+* LaurentPolynomial S :=
    fun {S : Type} [CommRing S] (q : ℕ) (hq : IsUnit (↑q : S)) ↦
      LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (UpperTheory.Reformulated.B.LaurentCharacterLambda.lam q hq)) (UpperTheory.Reformulated.B.LaurentCharacterLambda.tU S)
theorem UpperTheory.Reformulated.B.LaurentCharacterLambda.aux9 :
    ∀ (q : ℕ), LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1 : ℤ) = (1 : UpperTheory.Reformulated.B.LaurentCharacterLambda.LqR q) := by
  intro q
  exact UpperTheory.Reformulated.B.LaurentCharacterLambda.aux5 _
theorem UpperTheory.Reformulated.B.LaurentCharacterLambda.laurent_T_neg_one_mul_T_one :
    ∀ (q : ℕ), LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T (1 : ℤ) = (1 : UpperTheory.Reformulated.B.LaurentCharacterLambda.LqR q) := by
  intro q
  exact UpperTheory.Reformulated.B.LaurentCharacterLambda.aux6 _
noncomputable def UpperTheory.Reformulated.B.LaurentCharacterLambda.tR :
    (q : ℕ) → (UpperTheory.Reformulated.B.LaurentCharacterLambda.LqR q)ˣ :=
    fun (q : ℕ) ↦
      { val := LaurentPolynomial.T (1 : ℤ), inv := LaurentPolynomial.T (-1 : ℤ), val_inv := UpperTheory.Reformulated.B.LaurentCharacterLambda.aux9 q,
        inv_val := UpperTheory.Reformulated.B.LaurentCharacterLambda.laurent_T_neg_one_mul_T_one q : (UpperTheory.Reformulated.B.LaurentCharacterLambda.LqR q)ˣ }
noncomputable def UpperTheory.Reformulated.B.LaurentCharacterLambda.chi :
    {S : Type} →
      [inst : CommRing S] →
        (q : ℕ) →
          {R : Type} → [inst_1 : CommRing R] → (UpperTheory.Reformulated.B.LaurentCharacterLambda.LqR q →+* R) → (S →+* R) → LaurentPolynomial S →+* R :=
    fun {S : Type} [CommRing S] (q : ℕ) {R : Type} [CommRing R] (φ : UpperTheory.Reformulated.B.LaurentCharacterLambda.LqR q →+* R) (ψ : S →+* R) ↦
      LaurentPolynomial.eval₂ ψ
        ((Units.map (↑φ : UpperTheory.Reformulated.B.LaurentCharacterLambda.LqR q →* R) : (UpperTheory.Reformulated.B.LaurentCharacterLambda.LqR q)ˣ → Rˣ) (UpperTheory.Reformulated.B.LaurentCharacterLambda.tR q))


