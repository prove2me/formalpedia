-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.root_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:25:18.924523+00:00
-- url     : https://prove2.me/submissions/953f12da-42b7-40f5-9a97-3ccdfd15f4c3

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Theorems.hex_f5.hex_48.Thm_GlobalTheory_GoodCharsCompare_coeff_zero_iff
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
theorem _root_.solution {s : Finset ℕ} {φ : ℕ → (ZMod g)[X]} (h0 : (∏ c ∈ s, φ c).coeff 0 ≠ 0) {c : ℕ} (hc : c ∈ s)
    (hm : (φ c).Monic) {x : Fbar g} (hx : x ∈ rootsBar (φ c)) : x ≠ 0 := by
  rintro rfl
  rw [coeff_zero_prod] at h0
  exact (coeff_zero_iff hm.ne_zero).1 (Finset.prod_ne_zero_iff.1 h0 c hc) hx
end GlobalTheory.GoodCharsCompare
