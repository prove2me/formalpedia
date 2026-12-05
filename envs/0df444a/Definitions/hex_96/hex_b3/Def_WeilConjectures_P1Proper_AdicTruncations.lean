-- Prove2me | Definitions.hex_96.hex_b3.Def_WeilConjectures_P1Proper_AdicTruncations
-- name    : WeilConjectures_P1Proper_AdicTruncations
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:39:20.447392+00:00
-- url     : https://prove2.me/theorems/96b32cf1-1c18-4c96-9dab-293632d494e9
-- title:
--   Truncations of an adically complete base and of a scheme over it, and algebraization of compatible finite covers
-- statement:
--   Let $R$ be a noetherian ring, $I$ an ideal, and $f:X\to\operatorname{Spec}R$.
--   - `truncSpec n`: $\operatorname{Spec}(R/I^{n+1})\to\operatorname{Spec}R$; `truncTrans n`: the closed immersion $\operatorname{Spec}(R/I^{n+1})\to\operatorname{Spec}(R/I^{n+2})$; $X_n=X\times_R\operatorname{Spec}(R/I^{n+1})$ and `truncXn n`: $X_n\to X_{n+1}$, with their compatibilities.
--   - For $R$ $I$-adically complete and $f$ proper, a compatible system of finite covers of the $X_n$ comes from a finite cover of $X$ (`exists_isFinite_of_compatible_system`); these are the data of the formal algebraization statement in canonical form.
-- source:
--   Auxiliary statement of this formalization (standard algebraic geometry, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_90.hex_09.Thm_AlgebraicGeometry_exists_isFinite_of_forall_isFinite_isPullback_of_isProper_of_isAdicComplete
import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Truncations of an adically complete base and of a scheme over it, and algebraization of compatible finite covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false

universe u

variable (R : Type u) [CommRing R] (I : Ideal R)

/-- The closed immersion `Spec (R ⧸ I ^ (n + 1)) ⟶ Spec R`. -/
def truncSpec (n : ℕ) :
    Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (n + 1))))

lemma truncSpec_eq (n : ℕ) :
    truncSpec R I n = Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (n + 1)))) := rfl

lemma pow_succ_succ_le (n : ℕ) : I ^ (n + 1 + 1) ≤ I ^ (n + 1) :=
  Ideal.pow_le_pow_right (by omega)

/-- The closed immersion `Spec (R ⧸ I ^ (n + 1)) ⟶ Spec (R ⧸ I ^ (n + 2))`. -/
def truncTrans (n : ℕ) :
    Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of (R ⧸ I ^ (n + 1 + 1))) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (pow_succ_succ_le R I n)))

lemma truncTrans_comp (n : ℕ) : truncTrans R I n ≫ truncSpec R I (n + 1) = truncSpec R I n := by
  rw [truncTrans, truncSpec, truncSpec, ← Spec.map_comp]
  congr 1

variable {R I} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

/-- The induced morphism `X ×_R Spec (R ⧸ I ^ (n + 1)) ⟶ X ×_R Spec (R ⧸ I ^ (n + 2))`. -/
def truncXn (n : ℕ) :
    pullback f (truncSpec R I n) ⟶ pullback f (truncSpec R I (n + 1)) :=
  pullback.map f (truncSpec R I n) f (truncSpec R I (n + 1)) (𝟙 X) (truncTrans R I n) (𝟙 _)
    (by simp) (by simp [truncTrans_comp])

@[reassoc (attr := simp)]
lemma truncXn_fst (n : ℕ) :
    truncXn (I := I) f n ≫ pullback.fst f (truncSpec R I (n + 1)) =
      pullback.fst f (truncSpec R I n) := by
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma truncXn_snd (n : ℕ) :
    truncXn (I := I) f n ≫ pullback.snd f (truncSpec R I (n + 1)) =
      pullback.snd f (truncSpec R I n) ≫ truncTrans R I n := by
  exact pullback.lift_snd _ _ _

theorem exists_isFinite_of_compatible_system [IsNoetherianRing R] [IsAdicComplete I R]
    [IsProper f]
    (Y : ℕ → Scheme.{u}) (g : ∀ n : ℕ, Y n ⟶ pullback f (truncSpec R I n))
    [∀ n : ℕ, IsFinite (g n)] (yn : ∀ n : ℕ, Y n ⟶ Y (n + 1))
    (hY : ∀ n : ℕ, IsPullback (yn n) (g n) (g (n + 1)) (truncXn f n)) :
    ∃ (Yf : Scheme.{u}) (G : Yf ⟶ X) (_ : IsFinite G)
      (e : ∀ n : ℕ, pullback G (pullback.fst f (truncSpec R I n)) ≅ Y n),
      (∀ n : ℕ, (e n).hom ≫ g n = pullback.snd G (pullback.fst f (truncSpec R I n))) ∧
      (∀ n : ℕ,
        pullback.map G (pullback.fst f (truncSpec R I n)) G
            (pullback.fst f (truncSpec R I (n + 1))) (𝟙 Yf) (truncXn f n) (𝟙 X)
            (by rw [Category.comp_id, Category.id_comp])
            (by rw [Category.comp_id, truncXn_fst]) ≫ (e (n + 1)).hom =
          (e n).hom ≫ yn n) :=
  AlgebraicGeometry.exists_isFinite_of_forall_isFinite_isPullback_of_isProper_of_isAdicComplete
    R I X f (truncSpec R I) (truncSpec_eq R I) (truncTrans R I) (truncTrans_comp R I)
    (truncXn f) (truncXn_fst f) (truncXn_snd f) Y g yn hY

end WeilConjectures.P1Proper


