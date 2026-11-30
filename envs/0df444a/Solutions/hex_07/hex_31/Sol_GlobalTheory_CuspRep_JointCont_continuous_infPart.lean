-- Prove2me | solution 1 for GlobalTheory.CuspRep.JointCont.continuous_infPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:29:06.453856+00:00
-- url     : https://prove2.me/submissions/e3bbd2df-e57b-4beb-8288-f4bedc29f427

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn
import Theorems.hex_1a.hex_38.Thm_GlobalTheory_CuspRep_JointCont_continuous_unip
import Theorems.hex_43.hex_2c.Thm_GlobalTheory_CuspRep_JointCont_continuous_pInf
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.JointCont
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
namespace GlobalTheory.CuspRep.JointCont
theorem _root_.solution (g : GA E a) : Continuous (fun x : BlockIx a r → Ad E => toL (infPart g x).val) := by
  have h1 : Continuous (fun x : BlockIx a r → Ad E => fun p => pInf E (x p)) :=
    continuous_pi fun p => continuous_pInf.comp (continuous_apply p)
  have h2 : Continuous (fun x : BlockIx a r → Ad E =>
      ((infPart g x : GL (Fin a) (Cinf E)) : Matrix (Fin a) (Fin a) (Cinf E))) :=
    Units.continuous_val.comp ((continuous_unip.comp h1).mul continuous_const)
  exact h2
end GlobalTheory.CuspRep.JointCont
