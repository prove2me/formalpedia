-- Prove2me | Definitions.hex_15.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_LCMapPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LCMapPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:38.629457+00:00
-- url     : https://prove2.me/theorems/1524c7ea-d846-547e-ab36-0e8b03f7efa2
-- title:
--   LCMap Pf
-- statement:
--   Definitions and structural lemmas for LCMap Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCMapPf.lean

import Definitions.hex_83.hex_53.Def_Development_EtaleCohomology_EtaleSheaves_LocallyConstantH0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
namespace LateralTheory.E.LCMapPf
def TwNat : Prop := ∀ (q : ℕ) (i : ℤ) (V U : Scheme.{0}) (g : V ⟶ U) (ζ : Prim q Γ(U, ⊤)),
  Sec.res g (twGen i ζ) = twGen i (ζ.map g.appTop.hom)
def LCSep : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) (B : Type) [CommRing B] (Y : Type)
  (φ : LocallyConstant (PrimeSpectrum B) Y) (a b : Sec F (Spec (CommRingCat.of B))),
  (∀ (V : Scheme.{0}) (g : V ⟶ Spec (CommRingCat.of B)) (c : Y), (∀ v : V, φ (g.base v) = c) → Sec.res g a = Sec.res g b) → a = b
def LCGlue : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) (B : Type) [CommRing B] (Y : Type)
  (φ : LocallyConstant (PrimeSpectrum B) Y) (s : Y → Sec F (Spec (CommRingCat.of B))),
  ∃ t : Sec F (Spec (CommRingCat.of B)), ∀ (V : Scheme.{0}) (g : V ⟶ Spec (CommRingCat.of B)) (c : Y),
    (∀ v : V, φ (g.base v) = c) → Sec.res g t = Sec.res g (s c)
def sG {q : ℕ} (i : ℤ) {B : Type} [CommRing B] (ζ : Prim q B) (c : ZMod q) : Sec (tw q i) (Spec (CommRingCat.of B)) :=
  (ULift.up c : ULift (ZMod q)) • twGen i (gam ζ)
def tG (hG : LCGlue) {q : ℕ} (i : ℤ) {B : Type} [CommRing B] (ζ : Prim q B) (φ : LocallyConstant (PrimeSpectrum B) (ZMod q)) :
    Sec (tw q i) (Spec (CommRingCat.of B)) :=
  Classical.choose (hG (ZMod q) (tw q i) B (ZMod q) φ (sG i ζ))
def fibS (B : Type) [CommRing B] {Y : Type} (φ : LocallyConstant (PrimeSpectrum B) Y) : Sieve (Spec (CommRingCat.of B)) where
  arrows V g := ∃ c, ∀ v : V, φ (g.base v) = c
  downward_closed := by
    rintro V W g ⟨c, hc⟩ k
    exact ⟨c, fun w => hc (k.base w)⟩
end LateralTheory.E.LCMapPf


