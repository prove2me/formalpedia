-- Prove2me | solution 1 for GlobalTheory.CuspRep.ContAut.continuous_map_pInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:16:54.664164+00:00
-- url     : https://prove2.me/submissions/eba42967-ef79-456e-b2a3-815105fdf524

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Theorems.hex_c1.hex_bf.Thm_GlobalTheory_CuspRep_ContAut_continuous_pInf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Topology Matrix
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.ContAut
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
namespace GlobalTheory.CuspRep.ContAut
theorem _root_.solution :
    Continuous (GeneralLinearGroup.map (pInf E) : GA E a → GL (Fin a) (Cinf E)) :=
  Continuous.units_map _ (continuous_id.matrix_map (continuous_pInf E))
end GlobalTheory.CuspRep.ContAut
