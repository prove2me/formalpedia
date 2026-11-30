-- Prove2me | Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
-- name    : Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:23:35.874203+00:00
-- url     : https://prove2.me/theorems/f9c3ddd0-9f90-5b5e-a6fb-fec4466925dc
-- title:
--   Ulift Smul Eq
-- statement:
--   Definitions and structural lemmas for Ulift Smul Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UliftSmulEq.lean

import Definitions.hex_4e.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_TwTrivPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.MulPf
def Gen : Prop := ∀ (q : ℕ), ∃ μ : ∀ (j k l : ℤ), j + k = l → ∀ (X : Scheme.{0}), Sec (tw q k) X → (Sec (tw q j) X →+ Sec (tw q l) X),
  (∀ (j k l : ℤ) (h : j + k = l) {X Y : Scheme.{0}} (f : Y ⟶ X) (y : Sec (tw q k) X) (x : Sec (tw q j) X),
      Sec.res f (μ j k l h X y x) = μ j k l h Y (Sec.res f y) (Sec.res f x)) ∧
  (∀ (j k l : ℤ) (h : j + k = l) (X : Scheme.{0}) (ζ : Prim q Γ(X, ⊤)), μ j k l h X (twGen k ζ) (twGen j ζ) = twGen l ζ)
def LocGen : Prop := ∀ (q : ℕ) (j : ℤ) (X : Scheme.{0}) (ζ : Prim q Γ(X, ⊤)) (x : Sec (tw q j) X),
  ∃ S ∈ Scheme.etaleTopology X, ∀ ⦃Y : Scheme.{0}⦄ (f : Y ⟶ X), S f →
    ∃ c : ℤ, Sec.res f x = c • twGen j (ζ.map f.appTop.hom)
def RootPow : Prop := ∀ (q : ℕ) (Y : Scheme.{0}) (ζ : Prim q Γ(Y, ⊤)) (s : Finset (Prim q Γ(Y, ⊤))),
  ∃ S ∈ Scheme.etaleTopology Y, ∀ ⦃Z : Scheme.{0}⦄ (g : Z ⟶ Y), S g → ∀ ξ ∈ s,
    ∃ a : (ZMod q)ˣ, (ξ.map g.appTop.hom).1 = (ζ.map g.appTop.hom).1 ^ (a : ZMod q).val
end LateralTheory.E.MulPf


