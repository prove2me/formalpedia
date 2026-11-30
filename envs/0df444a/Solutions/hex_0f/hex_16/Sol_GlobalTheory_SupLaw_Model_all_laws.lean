-- Prove2me | solution 1 for GlobalTheory.SupLaw.Model.all_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:46:17.016137+00:00
-- url     : https://prove2.me/submissions/c01fdc8b-013c-407a-b625-3c9bcf77dcb4

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Theorems.hex_94.hex_72.Thm_GlobalTheory_SupLaw_Model_nontrivial_fm
import Theorems.hex_5a.hex_32.Thm_GlobalTheory_SupLaw_Model_supG
import Theorems.hex_e9.hex_b6.Thm_GlobalTheory_SupLaw_Model_supFull
import Theorems.hex_59.hex_ff.Thm_GlobalTheory_SupLaw_Model_offRange
import Theorems.hex_50.hex_66.Thm_GlobalTheory_SupLaw_Model_univSup_one
import Theorems.hex_16.hex_e7.Thm_GlobalTheory_SupLaw_Model_hkComm_scal
import Theorems.hex_f1.hex_b8.Thm_GlobalTheory_SupLaw_Model_hkSS_scal
import Theorems.hex_24.hex_b7.Thm_GlobalTheory_SupLaw_Model_supHk_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.SupLaw GlobalTheory.SupLaw.Model
open GlobalTheory.TwAll GlobalTheory.TwAll.Model
variable (D : D7)
variable (A : ∀ (i : D.ntw.Tw) (j : ℕ), ℕ → PlE D.host → Module.End (KK D i) (Pt D j → KK D i))
  (s : ∀ i : D.ntw.Tw, ℕ → KK D i)
namespace GlobalTheory.SupLaw.Model
theorem _root_.solution : ∃ (D' : D7) (E : XD D') (e : D'.ntw.Tw ≃ D.ntw.Tw), (∀ i, D'.ntw.NonzeroIndexPlace i ↔ D.ntw.NonzeroIndexPlace (e i)) ∧
    (∀ i, ∀ j ∈ Finset.Icc 1 D'.R.m, ∀ b, Nontrivial (D'.nexp.Fm i j b) ∧ E.Dat0 i j b = Set.univ ∧
      Function.Surjective (D'.nexp.th i j b)) ∧
    SupG D' ∧ SupFull D' ∧ SupHk D' ∧ UnivSup D' E ∧ HkComm D' ∧ OffRange D' ∧ HkSS D' :=
  ⟨rec D (scal D fun _ k => k) fun _ _ => 1, dat D _ _, Equiv.refl _, fun _ => Iff.rfl,
    fun i j hj b => ⟨nontrivial_fm D _ _ i j hj b, rfl, Function.surjective_id⟩,
    supG D _ _, supFull D _ _, supHk_nat D _, univSup_one D _, hkComm_scal D _ _, offRange D _ _, hkSS_scal D _ _⟩
end GlobalTheory.SupLaw.Model
