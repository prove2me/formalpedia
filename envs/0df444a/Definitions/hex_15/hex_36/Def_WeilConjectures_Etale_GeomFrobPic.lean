-- Prove2me | Definitions.hex_15.hex_36.Def_WeilConjectures_Etale_GeomFrobPic
-- name    : WeilConjectures_Etale_GeomFrobPic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:39:34.929082+00:00
-- url     : https://prove2.me/theorems/1536af7e-93b3-571e-b24a-56984feb0de7
-- title:
--   The $e$-th power of Frobenius on an algebraic closure of a finite field
-- statement:
--   Let $k$ be a finite field of characteristic $p$ with $p^e$ elements.
--   - The algebraic closure $\bar k$ has characteristic $p$ (instance).
--   - `sigmaK p e`: the ring automorphism $x\mapsto x^{p^e}$ of $\bar k$.
--   - For $f:X\to\operatorname{Spec}k$, the inverse of the isomorphism `tauSigma` of $\bar X$ intertwines the structure map $\bar X\to\operatorname{Spec}\bar k$ with $\operatorname{Spec}$ of $\sigma^{-1}$ (`inv_tauSigma_comp`).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0f.hex_05.Def_WeilConjectures_Etale_GeomCurveSystems
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The $e$-th power of Frobenius on an algebraic closure of a finite field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Twist

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of K))
  (N : ℕ) [NeZero N] {ζ ζ' : K} (hζ : IsPrimitiveRoot ζ N) (hζ' : IsPrimitiveRoot ζ' N) (m : ℕ)
  (hm : ζ' ^ m = ζ)

end Twist

section General

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]
  {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))
  [IsAlgClosed K] [IsAlgClosed K'] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 c']
  [IsProper c] [IsProper c'] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0) (hn' : (n : K') ≠ 0)

end General

section Geom

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (e : ℕ) (he : Nat.card k = p ^ e)

/-- The algebraic closure of a field of characteristic `p` has characteristic `p`. Registered as an instance. -/
instance instCharPAlgebraicClosure : CharP (AlgebraicClosure k) p :=
  charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p

/-- The `p^e`-power Frobenius automorphism of the algebraic closure. -/
abbrev sigmaK : AlgebraicClosure k ≃+* AlgebraicClosure k :=
  iterateFrobeniusEquiv (AlgebraicClosure k) p e

include he in

lemma inv_tauSigma_comp :
    inv (tauSigma p f) ≫ geomToSpec f =
      geomToSpec f ≫ Spec.map (CommRingCat.ofHom (sigmaK (k := k) p e).symm.toRingHom) := by
  have hτ : tauSigma p f ≫ geomToSpec f = geomToSpec f ≫ Fr p (Over.mk (toBase k)) := by
    unfold tauSigma
    exact pullback.lift_snd _ _ _
  rw [Fr_Spec_eq p e he] at hτ
  rw [IsIso.inv_comp_eq, ← Category.assoc, hτ, Category.assoc, ← Spec.map_comp]
  have : CommRingCat.ofHom (sigmaK (k := k) p e).symm.toRingHom ≫
      (RingEquiv.toCommRingCatIso (sigmaK (k := k) p e)).hom = 𝟙 _ := by
    ext a
    simp
  rw [this, Spec.map_id, Category.comp_id]

variable [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyIntegral f]

end Geom

end WeilConjectures.Etale


