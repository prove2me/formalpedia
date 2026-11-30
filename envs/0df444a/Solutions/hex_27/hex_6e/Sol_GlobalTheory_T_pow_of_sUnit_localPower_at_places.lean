-- Prove2me | solution 1 for GlobalTheory.T.pow_of_sUnit_localPower_at_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:36:11.569063+00:00
-- url     : https://prove2.me/submissions/c2ba6a5e-cb47-4fb0-9b69-2c7a96b28935

import Mathlib
import Definitions.hex_9f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowOfSUnitLocalPowerAtPlaces
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_ca.hex_47.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowOfSUnitLocalPowerAtPlacesStatement
import Theorems.hex_1e.hex_74.Thm_GlobalTheory_CNorm_pow_of_mem_sUnits_union_of_mem_finPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] [DecidableEq (HeightOneSpectrum (𝓞 F))] (ζ : F) (S T : Finset (HeightOneSpectrum (𝓞 F))), p.Prime → IsPrimitiveRoot ζ p → AdmP p F S → sUnits F (S ∪ T) ⊔ finPow p F T = ⊤ → ∀ y ∈ sUnits F (S ∪ T), y ∈ finPow p F S → ∃ r : F, r ^ p = (y : F) := by
  first | exact @GlobalTheory.CNorm.pow_of_mem_sUnits_union_of_mem_finPow | exact GlobalTheory.CNorm.pow_of_mem_sUnits_union_of_mem_finPow | (intros; apply GlobalTheory.CNorm.pow_of_mem_sUnits_union_of_mem_finPow <;> assumption)
end _root_.GlobalTheory.T
