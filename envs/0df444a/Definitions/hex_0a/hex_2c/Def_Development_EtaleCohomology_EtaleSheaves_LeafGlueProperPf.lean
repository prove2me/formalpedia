-- Prove2me | Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T22:12:40.742294+00:00
-- url     : https://prove2.me/theorems/0a2c82d9-5a03-5cc6-a430-641cb1ff450d
-- title:
--   Leaf Glue Proper Pf
-- statement:
--   Definitions and structural lemmas for Leaf Glue Proper Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueProperPf.lean

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
namespace LateralTheory.E.LeafGlueProperPf
structure Glued (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] (A B D : Subalgebra Ω L)
    (hAD : A ≤ D) (hBD : B ≤ D) where
  C0 : Scheme.{0}
  c0 : C0 ⟶ Sp Ω
  iA : Sp A ⟶ C0
  iB : Sp B ⟶ C0
  hiA : IsOpenImmersion iA
  hiB : IsOpenImmersion iB
  hcA : iA ≫ c0 = Spec.map (CommRingCat.ofHom (algebraMap Ω A))
  hcB : iB ≫ c0 = Spec.map (CommRingCat.ofHom (algebraMap Ω B))
  agree : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAD).toRingHom) ≫ iA =
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hBD).toRingHom) ≫ iB
  cover : Set.range iA.base ∪ Set.range iB.base = Set.univ
  inter : Set.range iA.base ∩ Set.range iB.base =
    Set.range (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAD).toRingHom) ≫ iA).base
def GH (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] (A B : Subalgebra Ω L) (u : L) : Prop :=
  u ≠ 0 ∧ u ∈ A ∧ u⁻¹ ∈ B ∧ Algebra.FiniteType Ω A ∧ Algebra.FiniteType Ω B ∧
  IsIntegrallyClosed A ∧ IsIntegrallyClosed B ∧ ringKrullDim A = 1 ∧ ringKrullDim B = 1 ∧
  IsFractionRing A L ∧ IsFractionRing B L ∧
  Algebra.adjoin Ω ((A : Set L) ∪ {u⁻¹}) = Algebra.adjoin Ω ((B : Set L) ∪ {u}) ∧
  (∀ V : ValuationSubring L, (∀ a : Ω, algebraMap Ω L a ∈ V) → (A : Set L) ⊆ V ∨ (B : Set L) ⊆ V)
abbrev Dr (Ω : Type) {L : Type} [Field Ω] [Field L] [Algebra Ω L] (A : Subalgebra Ω L) (u : L) : Subalgebra Ω L :=
  Algebra.adjoin Ω ((A : Set L) ∪ {u⁻¹})
theorem le_Dr_A {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (A : Subalgebra Ω L) (u : L) : A ≤ Dr Ω A u :=
  fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
theorem le_Dr_B {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (A B : Subalgebra Ω L) (u : L)
    (h : Algebra.adjoin Ω ((A : Set L) ∪ {u⁻¹}) = Algebra.adjoin Ω ((B : Set L) ∪ {u})) : B ≤ Dr Ω A u := by
  intro x hx
  show x ∈ Algebra.adjoin Ω ((A : Set L) ∪ {u⁻¹})
  rw [h]; exact Algebra.subset_adjoin (Set.mem_union_left _ hx)
def LeafGlueExists : Prop := ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] (A B : Subalgebra Ω L) (u : L)
  (h : GH Ω L A B u), Nonempty (Glued Ω L A B (Dr Ω A u) (le_Dr_A A u) (le_Dr_B A B u h.2.2.2.2.2.2.2.2.2.2.2.1))
def LeafGlueIntegral : Prop := ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] (A B : Subalgebra Ω L) (u : L)
  (h : GH Ω L A B u) (G : Glued Ω L A B (Dr Ω A u) (le_Dr_A A u) (le_Dr_B A B u h.2.2.2.2.2.2.2.2.2.2.2.1)),
  IsIntegral G.C0
def LeafGlueNormal : Prop := ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] (A B : Subalgebra Ω L) (u : L)
  (h : GH Ω L A B u) (G : Glued Ω L A B (Dr Ω A u) (le_Dr_A A u) (le_Dr_B A B u h.2.2.2.2.2.2.2.2.2.2.2.1)),
  ∀ y : G.C0, IsIntegrallyClosed (G.C0.presheaf.stalk y)
def LeafGlueDim : Prop := ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] (A B : Subalgebra Ω L) (u : L)
  (h : GH Ω L A B u) (G : Glued Ω L A B (Dr Ω A u) (le_Dr_A A u) (le_Dr_B A B u h.2.2.2.2.2.2.2.2.2.2.2.1)),
  topologicalKrullDim G.C0 = 1
def LeafGlueIsProper : Prop := ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] (A B : Subalgebra Ω L) (u : L)
  (h : GH Ω L A B u) (G : Glued Ω L A B (Dr Ω A u) (le_Dr_A A u) (le_Dr_B A B u h.2.2.2.2.2.2.2.2.2.2.2.1)),
  IsProper G.c0
def LeafGlueGeneric : Prop := ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] (A B : Subalgebra Ω L) (u : L)
  (h : GH Ω L A B u) (G : Glued Ω L A B (Dr Ω A u) (le_Dr_A A u) (le_Dr_B A B u h.2.2.2.2.2.2.2.2.2.2.2.1)),
  ∃ (x : G.C0) (ψ : Spec (G.C0.presheaf.stalk x) ⟶ Sp L), IsGenericPoint x (⊤ : Set G.C0) ∧
    ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap Ω L)) = G.C0.fromSpecStalk x ≫ G.c0
end LateralTheory.E.LeafGlueProperPf
end


