-- Prove2me | solution 1 for Formalism.IndefR.Fin.VacEx.eDy_mul_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:48:01.436293+00:00
-- url     : https://prove2.me/submissions/f9e3eb99-bcf4-47e3-a853-d832a90ff27a

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Theorems.hex_d2.hex_a5.Thm_Formalism_IndefR_Fin_VacEx_eDy_spec
import Theorems.hex_5b.hex_19.Thm_Formalism_IndefR_Fin_VacEx_eDy_of_not
import Theorems.hex_20.hex_b4.Thm_Formalism_IndefR_Fin_VacEx_placeIdem_mul
import Theorems.hex_f7.hex_b5.Thm_Formalism_IndefR_Fin_VacEx_idem_mul_eps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (hdy : DyadIdem D) (v' : HeightOneSpectrum (𝓞 D.host.F)) {v : HeightOneSpectrum (𝓞 D.host.F)}
    {ε : AF D.host.F} (hε : IsPlaceIdem D v ε) :
    eDy (D := D) v' * algebraMap (AF D.host.F) (AE D) ε = if v' = v then eDy v' else 0 := by
  by_cases h2 : (2 : 𝓞 D.host.F) ∈ v'.asIdeal
  · obtain ⟨⟨he, hc, -⟩, -, ε', hε', hs⟩ := eDy_spec hdy v' h2
    conv_lhs => rw [← idem_mul_eps he hc hs]
    rw [mul_assoc, ← map_mul, placeIdem_mul hε' hε]
    split_ifs
    · exact idem_mul_eps he hc hs
    · rw [map_zero, mul_zero]
  · rw [eDy_of_not v' h2, zero_mul]; split_ifs <;> rfl
end Formalism.IndefR.Fin.VacEx
