-- Prove2me | Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:28:47.191204+00:00
-- url     : https://prove2.me/theorems/8a457f09-5fe2-520c-b272-144cc500e063
-- title:
--   Leaf Exc Formal Pf
-- statement:
--   Definitions and structural lemmas for Leaf Exc Formal Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcFormalPf.lean

import Definitions.hex_fc.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.CohomologicalPurity
theorem chainsInrSq (q : ℕ) {P' P : Arrow Spc} (φ : P' ⟶ P) :
    (chains (ZMod q)).map (dbl.inr P') ≫ (chains (ZMod q)).map (dbl.map φ) =
      (chains (ZMod q)).map φ.right ≫ (chains (ZMod q)).map (dbl.inr P) := by
  rw [← Functor.map_comp, ← Functor.map_comp, dbl.inr_map]
abbrev cokC (q : ℕ) {P' P : Arrow Spc} (φ : P' ⟶ P) :=
  cokernel.map ((chains (ZMod q)).map (dbl.inr P')) ((chains (ZMod q)).map (dbl.inr P))
    ((chains (ZMod q)).map φ.right) ((chains (ZMod q)).map (dbl.map φ)) (chainsInrSq q φ)
def LeafExcIdent : Prop := ∀ (q : ℕ) (n i : ℤ), ∃ e : ∀ P : Arrow Spc,
    HK (ZMod q) (cokernel ((chains (ZMod q)).map (dbl.inr P))) (tw q i) n ≃+ Hs q P n i,
  ∀ {P' P : Arrow Spc} (φ : P' ⟶ P) (x : HK (ZMod q) (cokernel ((chains (ZMod q)).map (dbl.inr P))) (tw q i) n),
    Hs.pull q φ n i (e P x) = e P' (HK.pull (ZMod q) (cokC q φ) (tw q i) n x)
def LeafExcCx : Prop := ∀ (q : ℕ) {P' P : Arrow Spc} (φ : P' ⟶ P), IsIso (cokC q φ) → Exc q φ
def LeafExcDeg : Prop := ∀ (q : ℕ) {P' P : Arrow Spc} (φ : P' ⟶ P),
  (∀ p : SimplexCategoryᵒᵖ, IsIso (cokernel.map ((free (ZMod q)).map (P'.hom.app p)) ((free (ZMod q)).map (P.hom.app p))
    ((free (ZMod q)).map (φ.left.app p)) ((free (ZMod q)).map (φ.right.app p)) (freeSq _ φ p))) → IsIso (cokC q φ)
end LateralTheory.CohomologicalPurity


