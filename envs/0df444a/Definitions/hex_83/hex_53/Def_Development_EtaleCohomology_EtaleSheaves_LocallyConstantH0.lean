-- Prove2me | Definitions.hex_83.hex_53.Def_Development_EtaleCohomology_EtaleSheaves_LocallyConstantH0
-- name    : Development_EtaleCohomology_EtaleSheaves_LocallyConstantH0
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:48:37.458567+00:00
-- url     : https://prove2.me/theorems/83538f8d-17d7-50b4-835f-6be22dd3591d
-- title:
--   Locally Constant H0
-- statement:
--   Definitions and structural lemmas for Locally Constant H0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocallyConstantH0.lean

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut
namespace LateralTheory.E.LocallyConstantH0
def gam {q : ℕ} {B : Type} [CommRing B] (ζ : Prim q B) : Prim q Γ(Spec (CommRingCat.of B), ⊤) :=
  ζ.map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
def IsLCMap (q : ℕ) [NeZero q] (i : ℤ)
    (m : ∀ (B : Type) [CommRing B], Prim q B → (LocallyConstant (PrimeSpectrum B) (ZMod q) →+ Sec (tw q i) (Spec (CommRingCat.of B)))) :
    Prop :=
  (∀ (B C : Type) [CommRing B] [CommRing C] (f : B →+* C) (ζ : Prim q B) (φ : LocallyConstant (PrimeSpectrum B) (ZMod q)),
      Sec.res (Spec.map (CommRingCat.ofHom f)) (m B ζ φ) = m C (ζ.map f) (lcMap f φ)) ∧
  ∀ (B : Type) [CommRing B] (ζ : Prim q B) (c : ZMod q), m B ζ (LocallyConstant.const _ c) = c.val • twGen i (gam ζ)
def LCMap : Prop := ∀ (q : ℕ) [NeZero q] (i : ℤ), ∃ m, IsLCMap q i m
def LCBij : Prop := ∀ (q : ℕ) [NeZero q] (i : ℤ) m, IsLCMap q i m →
  ∀ (B : Type) [CommRing B] (ζ : Prim q B), Function.Bijective (m B ζ)
end LateralTheory.E.LocallyConstantH0


