-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairBr_mul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:46:40.190262+00:00
-- url     : https://prove2.me/submissions/fab33cee-1a37-4605-96c4-b7397ae8494e

import Theorems.hex_c7.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsPairClass_unique_of_inv
import Theorems.hex_49.hex_00.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_kbarT_rho_ofK
import Theorems.hex_a9.hex_b2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isPairClass_pairBr
import Theorems.hex_53.hex_4e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsPairClass_add_left
import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}

theorem solution (a b : Kˣ) (χ : charGrp (GK p K)) :
    pairBr p K (a * b) χ = pairBr p K a χ + pairBr p K b χ := by
  refine IsPairClass.unique_of_inv
    (fun g => kbarT_rho_ofK (p := p) (K := K) g (Additive.ofMul (a * b)))
    (isPairClass_pairBr (p := p) (K := K) (a * b) χ) ?_
  have hmul : ofK p K (Additive.ofMul (a * b)) =
      ofK p K (Additive.ofMul a) + ofK p K (Additive.ofMul b) :=
    (ofK p K).map_add (Additive.ofMul a) (Additive.ofMul b)
  rw [hmul]
  exact IsPairClass.add_left
    (fun g => kbarT_rho_ofK (p := p) (K := K) g (Additive.ofMul b))
    (isPairClass_pairBr (p := p) (K := K) a χ)
    (isPairClass_pairBr (p := p) (K := K) b χ)
