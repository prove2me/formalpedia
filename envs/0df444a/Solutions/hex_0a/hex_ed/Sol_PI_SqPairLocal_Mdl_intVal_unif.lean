-- Prove2me | solution 1 for PI.SqPairLocal.Mdl.intVal_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:50.709451+00:00
-- url     : https://prove2.me/submissions/8e46badc-5ac4-4fdc-9dcc-8513f9a0172a

import Definitions.hex_d7.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_PowerSeriesExpansionImageDenseWithDenominator
import Definitions.hex_b6.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_DetectIdeal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum WithZero IsLocalRing Topology Filter
open PI PI.SqPairLocal PI.SqPairLocal.Mdl
open PI.SqPairLocal Formalism.BasicNotions.Examples₂
variable {E : Type} [Field E] [NumberField E] [StarRing E] (v : HeightOneSpectrum (𝓞 E))
namespace PI.SqPairLocal.Mdl
theorem _root_.solution {ϖ : 𝓞 E} (h1 : ϖ ∈ v.asIdeal) (h2 : ϖ ∉ v.asIdeal ^ 2) :
    v.intValuation ϖ = exp (-1 : ℤ) := by
  have a1 : v.intValuation ϖ ≤ exp (-((1 : ℕ) : ℤ)) :=
    (intValuation_le_pow_iff_mem v ϖ 1).2 (by rw [pow_one]; exact h1)
  have a2 : ¬ v.intValuation ϖ ≤ exp (-((2 : ℕ) : ℤ)) := fun h =>
    h2 ((intValuation_le_pow_iff_mem v ϖ 2).1 h)
  have h0 : v.intValuation ϖ ≠ 0 := by
    intro h; apply a2; rw [h]; simp
  rw [← exp_log h0] at a1 a2 ⊢
  rw [exp_le_exp] at a1 a2
  congr 1; push_cast at a1 a2; omega
end PI.SqPairLocal.Mdl
