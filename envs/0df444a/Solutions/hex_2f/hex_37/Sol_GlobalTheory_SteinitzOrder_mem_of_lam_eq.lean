-- Prove2me | solution 1 for GlobalTheory.SteinitzOrder.mem_of_lam_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:03:40.906158+00:00
-- url     : https://prove2.me/submissions/07fb6929-459e-449f-928c-95655c6480d1

import Mathlib
import Definitions.hex_d3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableRisingS
import Definitions.hex_57.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegersOfMemHatO
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_9e.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicCompactDensity_ExistsNatLocal
import Definitions.hex_f5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderLatticeEqSteinitzFormCm
import Theorems.hex_d6.hex_f6.Thm_GlobalTheory_SteinitzOrder_conj_lam
import Theorems.hex_08.hex_63.Thm_GlobalTheory_SteinitzOrder_sub_conj_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SteinitzOrder
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
local notation "𝔽" => maximalRealSubfield E
local notation "cc" => IsCMField.complexConj E
namespace GlobalTheory.SteinitzOrder
theorem _root_.solution {θ ω : E} (hθ : θ ∉ 𝔽) (hω : lam θ ω = 1) (x : E) : x - lam θ x * ω ∈ 𝔽 := by
  refine (IsCMField.complexConj_eq_self_iff E _).1 ?_
  have h1 := sub_conj_eq hθ x
  have h2 := sub_conj_eq hθ ω
  rw [hω, one_mul] at h2
  rw [map_sub, map_mul, conj_lam]
  linear_combination -h1 + lam θ x * h2
end GlobalTheory.SteinitzOrder
