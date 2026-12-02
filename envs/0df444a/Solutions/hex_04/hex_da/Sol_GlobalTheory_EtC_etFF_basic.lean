-- Prove2me | solution 1 for GlobalTheory.EtC.etFF_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:28:34.456792+00:00
-- url     : https://prove2.me/submissions/8631d707-069c-4b08-bb5b-6e02eb4134f5

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_21.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatRingHomBasicProperties
import Theorems.hex_5f.hex_c5.Thm_GlobalTheory_EtC_etFF_iff_spec
import Theorems.hex_01.hex_54.Thm_GlobalTheory_EtC_etFF_isMultiplicative
import Theorems.hex_85.hex_50.Thm_GlobalTheory_EtC_etFF_isStableUnderCobaseChange
import Theorems.hex_51.hex_4c.Thm_GlobalTheory_EtC_etFF_respectsIso
import Theorems.hex_bc.hex_f6.Thm_GlobalTheory_EtC_finiteType_of_etFF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution :
    (EtFF.IsMultiplicative ∧ EtFF.IsStableUnderCobaseChange ∧ EtFF.RespectsIso) ∧
    (∀ (A B : CommRingCat.{0}) (g : A ⟶ B), EtFF g ↔ Etale (Spec.map g) ∧ Surjective (Spec.map g)) ∧
    ∀ (A B : CommRingCat.{0}) (g : A ⟶ B), EtFF g → Algebra.FiniteType ℤ A → Algebra.FiniteType ℤ B :=
  ⟨⟨etFF_isMultiplicative, etFF_isStableUnderCobaseChange, etFF_respectsIso⟩,
    fun _ _ g => etFF_iff_spec g, fun _ _ g hg hA => finiteType_of_etFF g hg hA⟩
end GlobalTheory.EtC
