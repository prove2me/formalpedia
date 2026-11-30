-- Prove2me | Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:40:59.221245+00:00
-- url     : https://prove2.me/theorems/10146867-bb46-5535-aafd-4171de28cf0d
-- title:
--   Leaf Geom Pf
-- statement:
--   Definitions and structural lemmas for Leaf Geom Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeomPf.lean

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2
namespace LateralTheory.E.LeafGeomPf
def vec0 {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b)) {n : ℕ} {X : Scheme.{0}}
    (x : Sx (PB (bsumOf V W)) n X) : Fin (a + b) → Scheme.Γ.obj (op X) :=
  ((show Fin (n + 1) ⥤ Um (a + b) (Scheme.Γ.obj (op X)) from
    ((pullback.snd (bsumOf V W) (PGL.pr (a + b))).app (op (SimplexCategory.mk n))).app (op X) x).obj 0).1
def First {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b)) {n : ℕ} {X : Scheme.{0}}
    (x : Sx (PB (bsumOf V W)) n X) : Prop :=
  Ideal.span (Set.range fun i : Fin a => vec0 V W x (Fin.castAdd b i)) = ⊤
def Second {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b)) {n : ℕ} {X : Scheme.{0}}
    (x : Sx (PB (bsumOf V W)) n X) : Prop :=
  Ideal.span (Set.range fun i : Fin b => vec0 V W x (Fin.natAdd a i)) = ⊤
def LeafHalf1 : Prop := ∀ {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b)),
  ∃ (U₁ : Spc) (f₁ : U₁ ⟶ PB (bsumOf V W)) (p₁ : U₁ ⟶ PB V), Mono f₁ ∧
    p₁ ≫ PB.pr V = f₁ ≫ PB.pr _ ∧ p₁ ≫ PB.line V = f₁ ≫ PB.line _ ∧
    ∀ (n : ℕ) (X : Scheme.{0}) (x : Sx (PB (bsumOf V W)) n X), First V W x → ∃ y : Sx U₁ n X, (f₁.app _).app _ y = x
def LeafHalf2 : Prop := ∀ {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b)),
  ∃ (U₂ : Spc) (f₂ : U₂ ⟶ PB (bsumOf V W)) (p₂ : U₂ ⟶ PB W), Mono f₂ ∧
    p₂ ≫ PB.pr W = f₂ ≫ PB.pr _ ∧ p₂ ≫ PB.line W = f₂ ≫ PB.line _ ∧
    ∀ (n : ℕ) (X : Scheme.{0}) (x : Sx (PB (bsumOf V W)) n X), Second V W x → ∃ y : Sx U₂ n X, (f₂.app _).app _ y = x
def LeafLocal : Prop := ∀ {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b)) (n : ℕ) (X : Scheme.{0})
  (x : Sx (PB (bsumOf V W)) n X), ∃ S : Sieve X, S ∈ Scheme.etaleTopology X ∧ ∀ (Y : Scheme.{0}) (k : Y ⟶ X), S.arrows k →
    First V W (((PB (bsumOf V W)).obj (op (SimplexCategory.mk n))).map k.op x) ∨
    Second V W (((PB (bsumOf V W)).obj (op (SimplexCategory.mk n))).map k.op x)
end LateralTheory.E.LeafGeomPf


