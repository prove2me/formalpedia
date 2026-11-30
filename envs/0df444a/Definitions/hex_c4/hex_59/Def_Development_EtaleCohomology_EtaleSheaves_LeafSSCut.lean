-- Prove2me | Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafSSCut
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:20:01.665083+00:00
-- url     : https://prove2.me/theorems/c459d4a2-bbf7-5622-b3dc-aff57fc74ec7
-- title:
--   Leaf SSCut
-- statement:
--   Definitions and structural lemmas for Leaf SSCut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSSCut.lean

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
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
namespace LateralTheory.E.LeafSSCut
def incl0 {R : Type} [CommRing R] (K : Cx R) [K.IsStrictlyLE 0] :
    (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).obj (K.X 0) ⟶ K :=
  HomologicalComplex.mkHomFromSingle (𝟙 _) (fun k _ =>
    (CochainComplex.isZero_of_isStrictlyLE K 0 k (by
      have : (0 : ℤ) + 1 = k := by assumption
      omega)).eq_of_tgt _ _)
instance chains_isStrictlyLE {R : Type} [CommRing R] (E : Spc) : CochainComplex.IsStrictlyLE ((chains R).obj E) 0 :=
  inferInstanceAs (CochainComplex.IsStrictlyLE (((chainsN R).obj E).extend ComplexShape.embeddingDownNat) 0)
def LeafFilt : Prop := E4.Hyps → ∀ (R : Type) [CommRing R] (K : Cx R) [K.IsStrictlyLE 0] (F : Shv R) (n : ℤ),
  (∀ r : ℕ, 0 < r → (r : ℤ) ≤ n →
    Finite (HK R ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).obj (K.X (-(r : ℤ)))) F (n - r))) →
  Finite (HK.pull R (incl0 K) F n).ker
def LeafCompare : Prop := E4.Hyps → ∀ (R : Type) [CommRing R] (F : Shv R) {Y X : Scheme.{0}} (f : Y ⟶ X) (n : ℤ),
  Eqv R (cechAug f) F → Finite (HK.pull R (incl0 ((chains R).obj (cech f))) F n).ker →
  Finite (pull R (sch.map f) F n).ker
def LeafTerms : Prop := E4.Hyps → ∀ (R : Type) [CommRing R] (F : Shv R) {Y X : Scheme.{0}} (f : Y ⟶ X) [IsProper f]
  (r : ℕ) (m : ℤ), (∀ (Z : Scheme.{0}) (g : Z ⟶ X), IsProper g → Finite (H R (sch.obj Z) F m)) →
  Finite (HK R ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).obj (((chains R).obj (cech f)).X (-(r : ℤ)))) F m)
end LateralTheory.E.LeafSSCut


