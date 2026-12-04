-- Prove2me | solution 1 for Formalism.IndefR.Fin.VacEx.placeIdem_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:37:00.033952+00:00
-- url     : https://prove2.me/submissions/b8c3a776-e01d-4d16-84e2-d829ed29cad4

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Theorems.hex_7a.hex_cb.Thm_Formalism_IndefR_Fin_VacEx_fstA_pairA
import Theorems.hex_4a.hex_e1.Thm_Formalism_IndefR_Fin_VacEx_sndA_pairA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Classical
namespace Formalism.IndefR.Fin.VacEx
theorem _root_.solution {v v' : HeightOneSpectrum (𝓞 D.host.F)} {ε ε' : AF D.host.F}
    (h : IsPlaceIdem D v ε) (h' : IsPlaceIdem D v' ε') : ε * ε' = if v = v' then ε else 0 := by
  obtain ⟨α, rfl, h1, h0⟩ := h
  obtain ⟨α', rfl, h1', h0'⟩ := h'
  split_ifs with hvv
  · subst hvv
    refine Fock.DRho.AF_ext D ?_ ?_
    · rw [map_mul, fstA_pairA, zero_mul]
    · rw [map_mul, sndA_pairA, sndA_pairA]
      refine Formalism.IndefR.Fin.af_ext fun w => ?_
      rw [map_mul]
      by_cases hw : w = v
      · subst hw; rw [h1', mul_one]
      · rw [h0 w hw, zero_mul]
  · refine Fock.DRho.AF_ext D ?_ ?_
    · rw [map_mul, fstA_pairA, zero_mul, map_zero]
    · rw [map_mul, sndA_pairA, sndA_pairA, map_zero]
      refine Formalism.IndefR.Fin.af_ext fun w => ?_
      rw [map_mul, map_zero]
      by_cases hw : w = v
      · subst hw; rw [h0' w hvv, mul_zero]
      · rw [h0 w hw, zero_mul]
end Formalism.IndefR.Fin.VacEx
