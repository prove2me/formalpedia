-- Prove2me | Definitions.hex_0c.hex_2d.Def_WeilConjectures_P1Proper_ThickenSystem
-- name    : WeilConjectures_P1Proper_ThickenSystem
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:36.631148+00:00
-- url     : https://prove2.me/theorems/0c2dba5a-dd7e-5d30-ac77-a77bf4cbe8fb
-- title:
--   A system of finite étale covers over the thickenings of the closed fibre
-- statement:
--   Given a proper $f:X\to\operatorname{Spec}R$ with thickenings $X_n$ and a finite étale cover of $X_0$, `stage n` is a finite étale cover of $X_n$, each obtained from the previous one by a pullback square (`next`, `isPullback_xn`), using the topological invariance of the étale site; the maps $g_n$ are finite and étale.
-- source:
--   Topological invariance of the étale site (SGA 1, Exp. IX, 4.10); Stacks Project, Tag 0A48; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_27.hex_a4.Def_WeilConjectures_P1Proper_NilpotentThickening
import Definitions.hex_0d.hex_94.Def_WeilConjectures_P1Proper_ThickenStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A system of finite étale covers over the thickenings of the closed fibre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace Thicken

variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of R))
  (sR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of R))

structure Stage (n : ℕ) where

  Y : Scheme.{0}

  g : Y ⟶ pullback f (sR n)
  isFinite : IsFinite g
  etale : Etale g

variable {f sR}

attribute [instance] Stage.isFinite Stage.etale

variable (hsR : ∀ n : ℕ, sR n = Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (n + 1)))))
  (tR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶
    Spec (CommRingCat.of (R ⧸ I ^ (n + 1 + 1))))
  (htR : ∀ n : ℕ, tR n ≫ sR (n + 1) = sR n)
  (xn : ∀ n : ℕ, pullback f (sR n) ⟶ pullback f (sR (n + 1)))
  (hxn₁ : ∀ n : ℕ, xn n ≫ pullback.fst f (sR (n + 1)) = pullback.fst f (sR n))
  (hxn₂ : ∀ n : ℕ, xn n ≫ pullback.snd f (sR (n + 1)) = pullback.snd f (sR n) ≫ tR n)

include htR hxn₁ hxn₂ in

lemma isPullback_xn (n : ℕ) :
    IsPullback (xn n) (pullback.snd f (sR n)) (pullback.snd f (sR (n + 1))) (tR n) := by
  refine IsPullback.of_right ?_ (hxn₂ n) (IsPullback.of_hasPullback f (sR (n + 1)))
  rw [hxn₁ n, htR n]
  exact IsPullback.of_hasPullback f (sR n)

variable [IsProper f]

include hsR htR hxn₁ hxn₂ in

lemma nonempty_next (n : ℕ) (S : Stage f sR n) :
    Nonempty (Σ' (T : Stage f sR (n + 1)) (y : S.Y ⟶ T.Y), IsPullback y S.g T.g (xn n)) := by
  obtain ⟨Y, q, hq, hq', j, hj⟩ :=
    exists_isFinite_etale_isPullback_of_isNilpotent' (isNilpotent_map_pow_succ I n)
      (pullback.snd f (sR (n + 1))) (tR n) (specQuotQuotIso I n)
      (specQuotQuotIso_hom_comp_eq_tR I sR hsR tR htR n) (xn n) (pullback.snd f (sR n))
      (isPullback_xn tR htR xn hxn₁ hxn₂ n) S.g
  exact ⟨⟨⟨Y, q, hq, hq'⟩, j, hj⟩⟩

def next (n : ℕ) (S : Stage f sR n) :
    Σ' (T : Stage f sR (n + 1)) (y : S.Y ⟶ T.Y), IsPullback y S.g T.g (xn n) :=
  Classical.choice (nonempty_next hsR tR htR xn hxn₁ hxn₂ n S)

variable (U₀ : Scheme.{0}) (g₀ : U₀ ⟶ pullback f (sR 0)) [IsFinite g₀] [Etale g₀]

def stage (n : ℕ) : Stage f sR n :=
  Nat.rec (motive := fun n ↦ Stage f sR n) ⟨U₀, g₀, inferInstance, inferInstance⟩
    (fun n S ↦ (next hsR tR htR xn hxn₁ hxn₂ n S).1) n

def Y (n : ℕ) : Scheme.{0} := (stage hsR tR htR xn hxn₁ hxn₂ U₀ g₀ n).Y

def g (n : ℕ) : Y hsR tR htR xn hxn₁ hxn₂ U₀ g₀ n ⟶ pullback f (sR n) :=
  (stage hsR tR htR xn hxn₁ hxn₂ U₀ g₀ n).g

instance g_isFinite (n : ℕ) : IsFinite (g hsR tR htR xn hxn₁ hxn₂ U₀ g₀ n) :=
  (stage hsR tR htR xn hxn₁ hxn₂ U₀ g₀ n).isFinite

instance g_etale (n : ℕ) : Etale (g hsR tR htR xn hxn₁ hxn₂ U₀ g₀ n) :=
  (stage hsR tR htR xn hxn₁ hxn₂ U₀ g₀ n).etale

def yn (n : ℕ) : Y hsR tR htR xn hxn₁ hxn₂ U₀ g₀ n ⟶ Y hsR tR htR xn hxn₁ hxn₂ U₀ g₀ (n + 1) :=
  (next hsR tR htR xn hxn₁ hxn₂ n (stage hsR tR htR xn hxn₁ hxn₂ U₀ g₀ n)).2.1

lemma isPullback_yn (n : ℕ) :
    IsPullback (yn hsR tR htR xn hxn₁ hxn₂ U₀ g₀ n) (g hsR tR htR xn hxn₁ hxn₂ U₀ g₀ n)
      (g hsR tR htR xn hxn₁ hxn₂ U₀ g₀ (n + 1)) (xn n) :=
  (next hsR tR htR xn hxn₁ hxn₂ n (stage hsR tR htR xn hxn₁ hxn₂ U₀ g₀ n)).2.2

lemma Y_zero : Y hsR tR htR xn hxn₁ hxn₂ U₀ g₀ 0 = U₀ := rfl

lemma g_zero : g hsR tR htR xn hxn₁ hxn₂ U₀ g₀ 0 = g₀ := rfl

end Thicken

theorem exists_thickening_system
    (R : Type) [CommRing R] (I : Ideal R)
    (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (sR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of R))
    (hsR : ∀ n : ℕ, sR n = Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (n + 1)))))
    (tR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶
      Spec (CommRingCat.of (R ⧸ I ^ (n + 1 + 1))))
    (htR : ∀ n : ℕ, tR n ≫ sR (n + 1) = sR n)
    (xn : ∀ n : ℕ, pullback f (sR n) ⟶ pullback f (sR (n + 1)))
    (hxn₁ : ∀ n : ℕ, xn n ≫ pullback.fst f (sR (n + 1)) = pullback.fst f (sR n))
    (hxn₂ : ∀ n : ℕ, xn n ≫ pullback.snd f (sR (n + 1)) = pullback.snd f (sR n) ≫ tR n)
    (U₀ : Scheme.{0}) (g₀ : U₀ ⟶ pullback f (sR 0)) [IsFinite g₀] [Etale g₀] :
    ∃ (Y : ℕ → Scheme.{0}) (g : ∀ n : ℕ, Y n ⟶ pullback f (sR n))
      (_ : ∀ n : ℕ, IsFinite (g n)) (_ : ∀ n : ℕ, Etale (g n))
      (yn : ∀ n : ℕ, Y n ⟶ Y (n + 1)) (_ : ∀ n : ℕ, IsPullback (yn n) (g n) (g (n + 1)) (xn n))
      (e : Y 0 ≅ U₀), e.hom ≫ g₀ = g 0 :=
  ⟨Thicken.Y hsR tR htR xn hxn₁ hxn₂ U₀ g₀, Thicken.g hsR tR htR xn hxn₁ hxn₂ U₀ g₀,
    inferInstance, inferInstance, Thicken.yn hsR tR htR xn hxn₁ hxn₂ U₀ g₀,
    Thicken.isPullback_yn hsR tR htR xn hxn₁ hxn₂ U₀ g₀, Iso.refl _, Category.id_comp _⟩

end WeilConjectures.P1Proper


