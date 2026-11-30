-- Prove2me | solution 1 for GlobalTheory.CompareInert.mem_Wint_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:01:11.814456+00:00
-- url     : https://prove2.me/submissions/22db041b-33b8-4550-a7e9-67b16d5af02a

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_60.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffRenameEquiv
import Definitions.hex_22.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralSubst
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_d1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeOfLiesOver
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWOfMulEqOne
import Theorems.hex_49.hex_a5.Thm_GlobalTheory_CompareInert_mem_Wp_of_kur
import Theorems.hex_a9.hex_cb.Thm_GlobalTheory_CompareInert_Wp_subset_Wfrac
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_CompareInert_Wfrac_subset_Kur
import Theorems.hex_e6.hex_f1.Thm_GlobalTheory_UnitModel_norm_le_one_of_mem_Wp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Classical
open GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CompareInert
open Formalism.MainNotions.GL3Theta
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompareInert
theorem _root_.solution {x : ℂ_[l]} : x ∈ product_zeroth_first_parts.Wint l ↔ x ∈ Wp l := by
  constructor
  · rintro ⟨h1, h2⟩
    exact mem_Wp_of_kur (Wfrac_subset_Kur h1) h2
  · intro h
    exact ⟨Wp_subset_Wfrac h, GlobalTheory.UnitModel.norm_le_one_of_mem_Wp h⟩
end GlobalTheory.CompareInert
