-- Prove2me | Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
-- name    : Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:43:27.992727+00:00
-- url     : https://prove2.me/theorems/041c1fbc-0a36-5129-a88a-7af0d22a5a36
-- title:
--   Mayer Vietoris Sequence
-- statement:
--   Definitions and structural lemmas for Mayer Vietoris Sequence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MayerVietorisSequence.lean

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
namespace LateralTheory.E.MayerVietorisSequence
def MVSpc : Prop := A1 → ∀ (R : Type) [CommRing R] (F : Shv R), ∃ d : ∀ {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E), Cover2 R f g →
  ∀ n : ℤ, H R (pullback f g) F n →+ H R E F (n + 1),
  (∀ {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E) (h : Cover2 R f g) (n : ℤ),
    (∀ a b, pull R (pullback.fst f g) F n a = pull R (pullback.snd f g) F n b ↔ ∃ x, pull R f F n x = a ∧ pull R g F n x = b) ∧
    (∀ c, d f g h n c = 0 ↔ ∃ a b, c = pull R (pullback.fst f g) F n a - pull R (pullback.snd f g) F n b) ∧
    ∀ x, (pull R f F (n + 1) x = 0 ∧ pull R g F (n + 1) x = 0) ↔ ∃ c, d f g h n c = x) ∧
  ∀ {U V E U' V' E' : Spc} (f : U ⟶ E) (g : V ⟶ E) (f' : U' ⟶ E') (g' : V' ⟶ E') (p : E ⟶ E') (u : U ⟶ U') (v : V ⟶ V')
    (hu : f ≫ p = u ≫ f') (hv : g ≫ p = v ≫ g') (h : Cover2 R f g) (h' : Cover2 R f' g') (n : ℤ) c,
    pull R p F (n + 1) (d f' g' h' n c) = d f g h n (pull R (pullback.map f g f' g' u v p hu hv) F n c)
def OpenCov : Prop := ∀ (R : Type) [CommRing R] {U V X : Scheme.{0}} (f : U ⟶ X) (g : V ⟶ X) [IsOpenImmersion f]
  [IsOpenImmersion g], Set.range f ∪ Set.range g = Set.univ → Cover2 R (sch.map f) (sch.map g)
def SchPB : Prop := ∀ {U V X : Scheme.{0}} (f : U ⟶ X) (g : V ⟶ X), IsIso (pullbackComparison sch f g)
variable (R : Type) [CommRing R]
end LateralTheory.E.MayerVietorisSequence
namespace LateralTheory.E.MayerVietorisSequence
end LateralTheory.E.MayerVietorisSequence
namespace LateralTheory.E.MayerVietorisSequence
def SES : Prop := ∀ (R : Type) [CommRing R] {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E), Cover2 R f g → ∃ w,
  (ShortComplex.mk (biprod.lift ((chains R).map (pullback.fst f g)) (-(chains R).map (pullback.snd f g)))
    (biprod.desc ((chains R).map f) ((chains R).map g)) w).ShortExact
def LES : Prop := ∀ (R : Type) [CommRing R] (F : Shv R), ∃ d : ∀ {N K L M : Cx R} (a : N ⟶ K) (b : N ⟶ L) (c : K ⟶ M)
    (e : L ⟶ M) (w : biprod.lift a (-b) ≫ biprod.desc c e = 0), (ShortComplex.mk _ _ w).ShortExact →
    ∀ n : ℤ, HK R N F n →+ HK R M F (n + 1),
  (∀ {N K L M : Cx R} (a : N ⟶ K) (b : N ⟶ L) (c : K ⟶ M) (e : L ⟶ M) (w : biprod.lift a (-b) ≫ biprod.desc c e = 0)
    (hS : (ShortComplex.mk _ _ w).ShortExact) (n : ℤ),
    (∀ x y, HK.pull R a F n x = HK.pull R b F n y ↔ ∃ z, HK.pull R c F n z = x ∧ HK.pull R e F n z = y) ∧
    (∀ t, d a b c e w hS n t = 0 ↔ ∃ x y, t = HK.pull R a F n x - HK.pull R b F n y) ∧
    ∀ z, (HK.pull R c F (n + 1) z = 0 ∧ HK.pull R e F (n + 1) z = 0) ↔ ∃ t, d a b c e w hS n t = z) ∧
  ∀ {N K L M N' K' L' M' : Cx R} (a : N ⟶ K) (b : N ⟶ L) (c : K ⟶ M) (e : L ⟶ M) (a' : N' ⟶ K') (b' : N' ⟶ L')
    (c' : K' ⟶ M') (e' : L' ⟶ M') (w : biprod.lift a (-b) ≫ biprod.desc c e = 0)
    (w' : biprod.lift a' (-b') ≫ biprod.desc c' e' = 0) (hS : (ShortComplex.mk _ _ w).ShortExact)
    (hS' : (ShortComplex.mk _ _ w').ShortExact) (φN : N ⟶ N') (φK : K ⟶ K') (φL : L ⟶ L') (φM : M ⟶ M'),
    a ≫ φK = φN ≫ a' → b ≫ φL = φN ≫ b' → c ≫ φM = φK ≫ c' → e ≫ φM = φL ≫ e' → ∀ (n : ℤ) t,
    HK.pull R φM F (n + 1) (d a' b' c' e' w' hS' n t) = d a b c e w hS n (HK.pull R φN F n t)
end LateralTheory.E.MayerVietorisSequence


