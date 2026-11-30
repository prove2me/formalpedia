-- Prove2me | solution 1 for TunnellMap.BlockGen.target_eq_signAct_canonical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T16:32:00.202545+00:00
-- url     : https://prove2.me/submissions/8f92e093-9554-46a3-b6cb-299555da60e7

import Definitions.hex_26.hex_ba.Def_TunnellMap_BlockGeneratorCorrect
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
import Definitions.hex_4e.hex_62.Def_TunnellMap_RecordSign
import Theorems.hex_4a.hex_49.Thm_TunnellMap_canonicalTargetLift_eq
import Theorems.hex_08.hex_46.Thm_TunnellMap_canonicalTargetLift_spec
import Theorems.hex_ae.hex_c7.Thm_TunnellMap_negTriple_residualTargetLift
import Theorems.hex_e6.hex_3a.Thm_TunnellMap_residualTargetLift_injective
import Theorems.hex_0d.hex_23.Thm_TunnellMap_signActA_neg_one
import Theorems.hex_42.hex_4b.Thm_TunnellMap_signActA_one
import Theorems.hex_5d.hex_e6.Thm_TunnellMap_targetLiftSign_mem
import Theorems.hex_b8.hex_58.Thm_TunnellMap_vsmul_neg_one
import Theorems.hex_aa.hex_a9.Thm_TunnellMap_vsmul_one
attribute [local simp] TunnellMap.signActA_neg_one
attribute [local simp] TunnellMap.signActA_one



set_option autoImplicit true
open TunnellMap
open TunnellMap.BlockGen
open OrderedGenerator
variable {n : ℤ} {s : BResidual n}
namespace TunnellMap.BlockGen
theorem _root_.solution (hnpos : 0 < n)
    (F : OrthogonalFrame (tau (residualSourceLift s))) (i : GeneratorIndex)
    {t : AResidual n} (ht : residualTargetLift t = targetValue s F i) :
    t = signActA hnpos ((recordOf s F i).sign)
      (canonicalAResidualRepresentative hnpos
        ((aResidualInvolution n hnpos).orbit t)) := by
  have hspec : residualTargetLift t =
      vsmul (targetLiftSign (residualTargetLift t))
        (canonicalTargetLift (residualTargetLift t)) :=
    canonicalTargetLift_spec _
  have hsign : (recordOf s F i).sign = targetLiftSign (residualTargetLift t) := by
    rw [recordOf, ht]
  have hcanon : canonicalTargetLift (residualTargetLift t) =
      residualTargetLift (canonicalAResidualRepresentative hnpos
        ((aResidualInvolution n hnpos).orbit t)) :=
    canonicalTargetLift_eq hnpos t
  rw [hsign]
  apply residualTargetLift_injective
  rcases targetLiftSign_mem (residualTargetLift t) with hm | hm
  · rw [hm, signActA_one]
    rw [hspec, hm, hcanon, vsmul_one]
  · rw [hm, signActA_neg_one, ← negTriple_residualTargetLift]
    rw [hspec, hm, hcanon, vsmul_neg_one]
end TunnellMap.BlockGen
