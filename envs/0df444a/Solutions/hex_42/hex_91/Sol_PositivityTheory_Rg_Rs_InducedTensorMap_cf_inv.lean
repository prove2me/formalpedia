-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.InducedTensorMap.cf_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:43:43.659164+00:00
-- url     : https://prove2.me/submissions/dc9a0ff7-38e4-4244-a137-7c9e9923d4f3

import Definitions.hex_76.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapC
import Definitions.hex_3c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvalSum
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_93.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapD
import Theorems.hex_e7.hex_17.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_cf_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace PositivityTheory.Rg.Rs.InducedTensorMap
theorem _root_.solution (a : ℕ) (k : Kinf E a) (g : GL (Fin a) (Af E)) : (cf a k g)⁻¹ = cf a k⁻¹ g⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [cf_mul, mul_inv_cancel, mul_inv_cancel, cf, map_one, map_one, map_one, mul_one]
end PositivityTheory.Rg.Rs.InducedTensorMap
