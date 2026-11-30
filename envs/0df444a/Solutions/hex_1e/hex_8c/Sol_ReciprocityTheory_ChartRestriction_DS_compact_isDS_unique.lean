-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.compact_isDS_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:56:14.19716+00:00
-- url     : https://prove2.me/submissions/ea4c35c5-c2c0-4bc6-a89a-f8fb7f7dac73

import Definitions.hex_f6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Arbitrary
import Definitions.hex_8d.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Compact
import Definitions.hex_64.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrime
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_5a.hex_90.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CompactIsDSUniqueOfCas
import Definitions.hex_57.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCore
import Definitions.hex_b1.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_VogDrop
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Theorems.hex_37.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_casOnSmooth_of_isDS
import Theorems.hex_09.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_cf_stdGap_of_pq
import Theorems.hex_0b.hex_7d.Thm_ReciprocityTheory_ChartRestriction_DS_compact_isDS_unique_of_cas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {lam : Fin n → ℝ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hpq : pOf ε = 0 ∨ qOf ε = 0) (hlam : S7.IsHCParam lam) (hDS : Formalism.MainNotions.S.IsDS ε lam σ)
    (T : S7.KType ε (lowK ε lam)) :
    CasOnSmooth ε lam σ ∧ (∀ S : Submodule ℂ H, Formalism.MainNotions.S.IsKTypeOf ε σ (Formalism.QuantumDeterminants.lowK ε lam) S → S = ⊤) ∧
      ∃ U : T.V ≃ₗᵢ[ℂ] H, ∀ k : S7.KG ε, ∀ v : T.V, U (T.op k v) = σ (S7.toMK k) (U v) := by
  have hcas := casOnSmooth_of_isDS hDS (cf_stdGap_of_pq hpq hlam.1)
  exact ⟨hcas, compact_isDS_unique_of_cas hpq hlam hDS hcas T⟩
end ReciprocityTheory.ChartRestriction.DS
