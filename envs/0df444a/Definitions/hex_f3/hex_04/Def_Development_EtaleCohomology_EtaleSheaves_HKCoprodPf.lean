-- Prove2me | Definitions.hex_f3.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_HKCoprodPf
-- name    : Development_EtaleCohomology_EtaleSheaves_HKCoprodPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:46.471248+00:00
-- url     : https://prove2.me/theorems/f3044e7e-e847-534a-82e0-ad5c49ef9881
-- title:
--   HKCoprod Pf
-- statement:
--   Definitions and structural lemmas for HKCoprod Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HKCoprodPf.lean

import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.HKCoprodPf
section General
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type} {K : ι → CochainComplex C ℤ} (c : Cofan K)
  (hc : ∀ p, IsColimit ((HomologicalComplex.eval C (ComplexShape.up ℤ) p).mapCocone c)) {L : CochainComplex C ℤ}
def cof (L : CochainComplex C ℤ) {n : ℤ} (b : ∀ j, Cochain (K j) L n) (p q : ℤ) (hpq : p + n = q) :
    Cocone (Discrete.functor K ⋙ HomologicalComplex.eval C (ComplexShape.up ℤ) p) where
  pt := L.X q
  ι :=
    { app := fun k => (b k.as).v p q hpq
      naturality := by
        rintro ⟨i⟩ ⟨k⟩ ⟨⟨h⟩⟩
        cases h
        exact (Category.id_comp _).trans (Category.comp_id _).symm }
def glue (hc : ∀ p, IsColimit ((HomologicalComplex.eval C (ComplexShape.up ℤ) p).mapCocone c)) {n : ℤ}
    (b : ∀ j, Cochain (K j) L n) : Cochain c.pt L n :=
  Cochain.mk fun p q hpq => (hc p).desc (cof L b p q hpq)
end General
end LateralTheory.E.HKCoprodPf


