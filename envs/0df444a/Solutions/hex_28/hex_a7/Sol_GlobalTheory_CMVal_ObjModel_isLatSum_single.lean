-- Prove2me | solution 1 for GlobalTheory.CMVal.ObjModel.isLatSum_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:51:10.855134+00:00
-- url     : https://prove2.me/submissions/c1a8d060-baf9-4521-a8cb-4249e3a87972

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfVal
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
import Theorems.hex_fa.hex_44.Thm_GlobalTheory_CMVal_ObjModel_term_out
import Theorems.hex_6f.hex_da.Thm_GlobalTheory_CMVal_ObjModel_term_differentiable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.ObjModel
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I]
namespace GlobalTheory.CMVal.ObjModel
theorem _root_.solution [IsTotallyComplex E] {φ : I → E →+* ℂ} (h : IsCMType φ) (s : ℕ) (κ : I → ℕ) {a : E} (ha : a ≠ 0) :
    IsLatSum φ (2 * s) κ {a} fun σ => term φ (2 * s) κ σ a := by
  refine ⟨term_differentiable φ _ κ ha, fun σ _ => ?_⟩
  have := hasSum_single (f := fun q : modUnits ({a} : Set E) => term φ (2 * s) κ σ q.1.out)
    (⟨Quotient.mk _ a, a, rfl, ha, rfl⟩ : modUnits ({a} : Set E)) (by
      rintro ⟨_, x, rfl, _, rfl⟩ hb
      exact absurd rfl hb)
  rwa [term_out h] at this
end GlobalTheory.CMVal.ObjModel
