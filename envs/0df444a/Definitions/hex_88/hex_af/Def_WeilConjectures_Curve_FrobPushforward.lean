-- Prove2me | Definitions.hex_88.hex_af.Def_WeilConjectures_Curve_FrobPushforward
-- name    : WeilConjectures_Curve_FrobPushforward
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:28.300487+00:00
-- url     : https://prove2.me/theorems/88af3df5-c413-5e60-98a3-b9bcd0f4fb22
-- title:
--   The linear endomorphism $x\mapsto\psi(x)^{p^e}$ of a field extension attached to a Frobenius-semilinear automorphism, and its action on places
-- statement:
--   Let $K$ be a perfect field of characteristic $p$, $F$ a field extension of $K$, $e$ a natural number and $\psi$ a ring automorphism of $F$ with $\psi(a)=a^{1/p^e}$ for $a\in K$ (that is, $\psi$ restricts on $K$ to the inverse of the $p^e$-power Frobenius). A place of $F/K$ is a discrete valuation subring of $F$ containing $K$ and different from $F$.
--
--   - `Curve.frobAlg`: the $K$-algebra endomorphism $x\mapsto\psi(x)^{p^e}$ of $F$; `Curve.frobAlg_apply` states this formula.
--   - `Curve.isIntegral_frobAlg`: it is integral as a ring homomorphism.
--   - `Curve.ValuationSubring.pow_mem_iff`: for a valuation subring $O$ of $F$ and $n\neq0$, $y^n\in O$ if and only if $y\in O$.
--   - `Curve.restrictAlong_frobAlg`: for a place $w$ of $F/K$, the restriction of $w$ along `frobAlg` (its preimage) is the image of $w$ under the inverse of the bijection of places induced by $\psi$.
--
--   **Formalization Note.** Places are `AlgebraicCurve.Place K F`; restriction is `Place.restrictAlong` and the bijection induced by $\psi$ is `placeEquivT`, both defined in other bundles. The fields are in arbitrary universes. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[CharP F p]` is not a hypothesis of `pow_mem_iff`; `(hψ : ∀ a, ψ (algebraMap K F a) = algebraMap K F ((iterateFrobeniusEquiv K p e).symm a))` is not a hypothesis of `pow_mem_iff`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
set_option autoImplicit false

noncomputable section

open AlgebraicCurve

namespace WeilConjectures.Curve

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime] [CharP K p]
  [CharP F p] [PerfectRing K p] (e : ℕ) (ψ : F ≃+* F)
  (hψ : ∀ a, ψ (algebraMap K F a) = algebraMap K F ((iterateFrobeniusEquiv K p e).symm a))

include hψ in

def _root_.WeilConjectures.Curve.frobAlg : F →ₐ[K] F :=
  { toRingHom := (iterateFrobenius F p e).comp ψ.toRingHom
    commutes' := fun a ↦ by
      change iterateFrobenius F p e (ψ (algebraMap K F a)) = _
      rw [hψ, iterateFrobenius_def, ← map_pow]
      congr 1
      have := (iterateFrobeniusEquiv K p e).apply_symm_apply a
      rwa [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this }

lemma _root_.WeilConjectures.Curve.frobAlg_apply (x : F) : WeilConjectures.Curve.frobAlg p e ψ hψ x = ψ x ^ p ^ e := by
  change iterateFrobenius F p e (ψ x) = _
  rw [iterateFrobenius_def]

lemma _root_.WeilConjectures.Curve.isIntegral_frobAlg : (WeilConjectures.Curve.frobAlg p e ψ hψ).toRingHom.IsIntegral := by
  intro x
  refine ⟨Polynomial.X ^ p ^ e - Polynomial.C (ψ.symm x),
    Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  change x ^ p ^ e - WeilConjectures.Curve.frobAlg p e ψ hψ (ψ.symm x) = 0
  rw [WeilConjectures.Curve.frobAlg_apply, RingEquiv.apply_symm_apply, sub_self]


lemma _root_.WeilConjectures.Curve.ValuationSubring.pow_mem_iff (O : ValuationSubring F) {n : ℕ} (hn : n ≠ 0) (y : F) :
    y ^ n ∈ O ↔ y ∈ O := by
  refine ⟨fun h ↦ ?_, fun h ↦ O.pow_mem h n⟩
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff_of_nonneg zero_le hn).1 h


theorem _root_.WeilConjectures.Curve.restrictAlong_frobAlg (w : Place K F) :
    Place.restrictAlong (WeilConjectures.Curve.frobAlg p e ψ hψ) (WeilConjectures.Curve.isIntegral_frobAlg p e ψ hψ) w =
      (WeilConjectures.Curve.placeEquivT (iterateFrobeniusEquiv K p e).symm ψ hψ).symm w := by
  apply Place.ext
  ext x
  change WeilConjectures.Curve.frobAlg p e ψ hψ x ∈ w.toValuationSubring ↔ ψ x ∈ w.toValuationSubring
  rw [WeilConjectures.Curve.frobAlg_apply]
  exact WeilConjectures.Curve.ValuationSubring.pow_mem_iff _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) _

end WeilConjectures.Curve

end


