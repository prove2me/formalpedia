-- Prove2me | solution 1 for TunnellMap.RecordDA.residualMapExec_bijective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T17:32:34.796878+00:00
-- url     : https://prove2.me/submissions/566b28b3-0f7c-4c88-bb4f-dac32600c084

import Definitions.hex_b6.hex_0b.Def_TunnellMap_ComputableRoster
import Definitions.hex_ab.hex_42.Def_TunnellMap_InverseByRerun
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Definitions.hex_01.hex_82.Def_TunnellMap_ComputablePipeline
import Theorems.hex_e3.hex_00.Thm_TunnellMap_RecordDA_inverseByRerunExec_residualMapExec
import Theorems.hex_88.hex_b3.Thm_TunnellMap_RecordDA_residualMapExec_inverseByRerunExec

set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}
variable [Fintype (BOddRep n)]
variable [Fintype (ARep n)]
namespace TunnellMap.RecordDA
theorem _root_.solution (hn : Odd n) (hnpos : 0 < n)
    (hsq : Squarefree n)
    (hcard : Fintype.card (bResidualInvolution n).Orbit =
      Fintype.card (aResidualInvolution n hnpos).Orbit)
    (fallbackA : AResidual n) (fallbackB : BResidual n) :
    Function.Bijective (residualMapExec hnpos hsq fallbackA) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨inverseByRerunExec hsq fallbackB,
      inverseByRerunExec_residualMapExec hn hnpos hsq hcard fallbackA fallbackB,
      residualMapExec_inverseByRerunExec hn hnpos hsq hcard fallbackA fallbackB⟩
end TunnellMap.RecordDA
