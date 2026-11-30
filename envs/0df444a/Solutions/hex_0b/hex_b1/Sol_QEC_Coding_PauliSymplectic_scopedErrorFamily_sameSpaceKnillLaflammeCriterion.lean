-- Prove2me | solution 1 for QEC.Coding.PauliSymplectic.scopedErrorFamily_sameSpaceKnillLaflammeCriterion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T20:12:28.676182+00:00
-- url     : https://prove2.me/submissions/f05d3537-a5ce-4aa5-a95b-e3595c0b4c50

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Theorems.hex_7b.hex_e0.Thm_QEC_Coding_PauliSymplectic_scopedErrorFamily_indexedKnillLaflammeConditionWithScalar
import Theorems.hex_d6.hex_d0.Thm_QEC_Semantics_FiniteKrausFamily_sameSpaceKnillLaflammeCriterion_iff_exists_indexed_scalar


set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open Classical
open scoped BigOperators
universe u w
open QEC.Coding.PauliSymplectic
variable {ι : Type u} [Fintype ι]
variable [DecidableEq ι]
namespace QEC.Coding.PauliSymplectic
theorem _root_.solution
    (xCode zCode : LinearCode (ZMod 2) ι)
    (hdual : zCode.carrier ≤ xCode.dual.carrier)
    {dX dZ t : Nat}
    (hminX : MinimumDistance zCode.dual dX)
    (hminZ : MinimumDistance xCode.dual dZ)
    (hbound : 2 * t < min dX dZ) :
    (scopedErrorFamily (ι := ι) t).sameSpaceKnillLaflammeCriterion
      (binaryCSSQuantumCodeOfDualLe xCode zCode hdual) := by
  exact
    ((Semantics.FiniteKrausFamily.sameSpaceKnillLaflammeCriterion_iff_exists_indexed_scalar
      (scopedErrorFamily (ι := ι) t)
      (binaryCSSQuantumCodeOfDualLe xCode zCode hdual)).2
        ⟨scopedErrorFamilyKLScalar (ι := ι) t,
          scopedErrorFamily_indexedKnillLaflammeConditionWithScalar
            xCode zCode hdual hminX hminZ hbound⟩)
end QEC.Coding.PauliSymplectic
