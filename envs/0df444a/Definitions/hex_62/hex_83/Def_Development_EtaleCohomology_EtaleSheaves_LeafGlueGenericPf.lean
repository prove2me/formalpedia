-- Prove2me | Definitions.hex_62.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueGenericPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafGlueGenericPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T22:37:02.409879+00:00
-- url     : https://prove2.me/theorems/62833489-db1f-4d9f-80f3-16268cf719f1
-- title:
--   Leaf Glue Generic Pf
-- statement:
--   Definitions and structural lemmas for Leaf Glue Generic Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueGenericPf.lean

import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry.StructureSheaf CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafGlueProperPf
namespace LateralTheory.E.LeafGlueGenericPf
example (A : Type) [CommRing A] : Sp A = Spec (CommRingCat.of A) := rfl
def eta (A : Type) [CommRing A] [IsDomain A] : Sp A := ⟨⊥, Ideal.isPrime_bot⟩
def etaT (A : Type) [CommRing A] [IsDomain A] : PrimeSpectrum.Top A := ⟨⊥, Ideal.isPrime_bot⟩
def psi0 {A L : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L] :
    L →+* (structurePresheafInCommRingCat A).stalk (etaT A) := by
  have : (etaT A).asIdeal.IsPrime := Ideal.isPrime_bot
  exact IsLocalization.lift (M := nonZeroDivisors A) (S := L)
    (g := algebraMap A ((structurePresheafInCommRingCat A).stalk (etaT A))) (by
      intro y
      have hy : (y : A) ∈ (etaT A).asIdeal.primeCompl := by
        intro h0; exact nonZeroDivisors.ne_zero y.2 h0
      exact IsLocalization.map_units ((structurePresheafInCommRingCat A).stalk (etaT A))
        (⟨y, hy⟩ : (etaT A).asIdeal.primeCompl))
example {A : Type} [CommRing A] [IsDomain A] : (structurePresheafInCommRingCat A).stalk (etaT A) = (Sp A).presheaf.stalk (eta A) := rfl
end LateralTheory.E.LeafGlueGenericPf


