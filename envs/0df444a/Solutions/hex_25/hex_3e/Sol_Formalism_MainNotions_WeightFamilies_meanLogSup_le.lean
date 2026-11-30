-- Prove2me | solution 1 for Formalism.MainNotions.WeightFamilies.meanLogSup_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:13:07.777263+00:00
-- url     : https://prove2.me/submissions/4bb49842-beb3-4218-add1-c5750052abce

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_91.hex_1c.Def_Formalism_GelfandTransference_EnergyIdentity
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightFamilies
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped ComplexOrder
attribute [instance] Prov.fKO Prov.nfKO Prov.acgC Prov.modC Prov.fdC Prov.modOC Prov.towC
  Prov.acgF Prov.modF
variable {D : D7} (X : Prov D)
namespace Formalism.MainNotions.WeightFamilies
theorem _root_.solution {j : ℕ} {ka : Wt D j} (F : X.Cusp j ka) {b : ℝ}
    (h : ∀ σ : X.KO →+* ℂ, Real.log (X.supN j ka σ F) ≤ b) : meanLogSup X F ≤ b := by
  unfold meanLogSup
  have hc : (0 : ℝ) < (Fintype.card (X.KO →+* ℂ) : ℝ) := by
    have h0 : 0 < Fintype.card (X.KO →+* ℂ) := by
      first
      | (rw [NumberField.Embeddings.card]; exact Module.finrank_pos)
      | exact Fintype.card_pos
    exact_mod_cast h0
  rw [div_le_iff₀ hc]
  calc (∑ σ : X.KO →+* ℂ, Real.log (X.supN j ka σ F)) ≤ ∑ _σ : X.KO →+* ℂ, b :=
        Finset.sum_le_sum fun σ _ => h σ
    _ = b * (Fintype.card (X.KO →+* ℂ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
end Formalism.MainNotions.WeightFamilies
