-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.label_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:28:40.054408+00:00
-- url     : https://prove2.me/submissions/0541694e-b39b-4588-bba3-3b4c255f5bd9

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Theorems.hex_78.hex_02.Thm_GlobalTheory_GoodCharsCompare_exists_unit_of_pow
import Theorems.hex_0e.hex_f0.Thm_GlobalTheory_GoodCharsCompare_unit_pow
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1b.hex_1d.Thm_GlobalTheory_GoodCharsCompare_exists_preimage
import Theorems.hex_2e.hex_6d.Thm_GlobalTheory_GoodCharsCompare_labelChar_eq
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_GoodCharsCompare_rootC_prim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
theorem _root_.solution {ω : Fbar g →*₀ ℂ} (hω : Function.Injective ω) {θ : (ZMod g)ˣ → ℂ} {a a' : (ZMod g)ˣ}
    (h : IsTameLabel ω θ a) (h' : IsTameLabel ω θ a') : a = a' := by
  obtain ⟨y, hy, hy'⟩ := exists_preimage hω one_pos (rootC_prim (g := g) one_pos).pow_eq_one
  obtain ⟨z, rfl⟩ := exists_unit_of_pow hy
  have e := (h z).symm.trans (h' z)
  rw [← pow_one (rootC _)] at hy'
  rw [labelChar_eq ω one_pos (unit_pow a) hy', labelChar_eq ω one_pos (unit_pow a') hy', pow_one, pow_one] at e
  exact Units.ext ((algebraMap (ZMod g) (Fbar g)).injective (hω e))
end GlobalTheory.GoodCharsCompare
