-- Prove2me | Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
-- name    : Development_EtaleCohomology_EtaleSheaves_ConeExcision
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:24:52.738397+00:00
-- url     : https://prove2.me/theorems/0aa62248-b1ab-5f46-ab15-861ab841d164
-- title:
--   Cone Excision
-- statement:
--   Definitions and structural lemmas for Cone Excision, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision.lean

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC LateralTheory.E.t_E6Cut
namespace LateralTheory.E.LeafExcPf
def LeafMono : Prop := ∀ (R : Type) [CommRing R] {E E' : Spc} (f : E ⟶ E') [Mono f] (n : ℤ),
  Mono (((chains R).map f).f n)
def LeafSq : Prop := ∀ (R : Type) [CommRing R] {U E' E : Spc} (f : U ⟶ E) [Mono f] (g : E' ⟶ E),
  (∀ (p : ℕ) (T : Scheme.{0}) (y : Sx E p T), EtLoc T fun V k =>
    (∃ u : Sx U p V, sxMap f u = sxRes k y) ∨ ∃ a : Sx E' p V, sxMap g a = sxRes k y) →
  (∀ (p : ℕ) (T : Scheme.{0}) (a b : Sx E' p T), sxMap g a = sxMap g b → EtLoc T fun V k =>
    sxRes k a = sxRes k b ∨ ∃ u : Sx U p V, sxMap f u = sxRes k (sxMap g a)) →
  ∀ n : ℤ, IsPushout (((chains R).map (pullback.snd f g)).f n) (((chains R).map (pullback.fst f g)).f n)
    (((chains R).map g).f n) (((chains R).map f).f n)
def LeafConePush : Prop := A1 → ∀ (R : Type) [CommRing R] (F : Shv R) {K' L' K L : Cx R}
  (a : K' ⟶ L') (u : K' ⟶ K) (v : L' ⟶ L) (b : K ⟶ L), a ≫ v = u ≫ b →
  (∀ n, Mono (a.f n)) → (∀ n, Mono (b.f n)) → (∀ n, IsPushout (a.f n) (u.f n) (v.f n) (b.f n)) →
  ∀ n : ℤ, (Subsingleton (HK R (mappingCone a) F n) ↔ Subsingleton (HK R (mappingCone b) F n))
end LateralTheory.E.LeafExcPf


