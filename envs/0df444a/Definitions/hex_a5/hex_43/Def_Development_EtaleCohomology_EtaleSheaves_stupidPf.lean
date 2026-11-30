-- Prove2me | Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
-- name    : Development_EtaleCohomology_EtaleSheaves_stupidPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:23:06.366869+00:00
-- url     : https://prove2.me/theorems/a5433618-513a-54c4-9786-ea4bf82b3bc2
-- title:
--   stupid Pf
-- statement:
--   Definitions and structural lemmas for stupid Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/stupidPf.lean

import Definitions.hex_87.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_CxDescPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex LateralTheory.E.CxDescPf
namespace LateralTheory.E.stupidPf
def trunc0 : Prop := ∀ (R : Type) [CommRing R] {K L : Cx R} [K.IsStrictlyLE 0] [L.IsStrictlyLE 0] (g : K ⟶ L),
  ∃ (eK : tr K 0 ≅ (CochainComplex.singleFunctor (Shv R) 0).obj (K.X (-((0 : ℕ) : ℤ))))
    (eL : tr L 0 ≅ (CochainComplex.singleFunctor (Shv R) 0).obj (L.X (-((0 : ℕ) : ℤ)))),
    trm g 0 ≫ eL.hom = eK.hom ≫ (CochainComplex.singleFunctor (Shv R) 0).map (g.f (-((0 : ℕ) : ℤ)))
def incl : Prop := ∀ (R : Type) [CommRing R] (I : Cx R) [I.IsStrictlyGE 0] {K L : Cx R} (g : K ⟶ L) (N : ℕ),
  ∃ (ιK : tr K N ⟶ K) (ιL : tr L N ⟶ L), trm g N ≫ ιL = ιK ≫ g ∧
    ∀ n : ℤ, n + 1 ≤ (N : ℤ) → Function.Bijective (cpull ιK I n) ∧ Function.Bijective (cpull ιL I n)
end LateralTheory.E.stupidPf


