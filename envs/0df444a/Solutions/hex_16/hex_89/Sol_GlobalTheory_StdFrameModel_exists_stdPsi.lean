-- Prove2me | solution 1 for GlobalTheory.StdFrameModel.exists_stdPsi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:39:30.200045+00:00
-- url     : https://prove2.me/submissions/13e374b3-805b-4f40-90da-f830d278b44c

import Mathlib
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Definitions.hex_51.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemStdLatticeIffIntegralCoords
import Theorems.hex_a8.hex_65.Thm_GlobalTheory_StdFrame_orthFrame_stdSpace
import Theorems.hex_ef.hex_ef.Thm_GlobalTheory_StdFrameModel_stdPsi_unitPsi
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.principalLevelFrame GlobalTheory.StdFrame
open scoped TensorProduct Matrix
namespace GlobalTheory.StdFrameModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.StdFrame.instCMHostS
variable {D : D7}
end GlobalTheory.StdFrameModel
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.principalLevelFrame GlobalTheory.StdFrame
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.StdFrameModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.StdFrame.instCMHostS
variable {D : D7}
theorem solution (D : D7) (n : ℕ) :
    ∃ (V : HSp D) (P : RowPsi V V.rank), V.rank = n ∧ StdPsi (hostF_eq D) P := by
  exact ⟨Examples₂.stdSpace Examples₂.star_isIntegral n (fun _ => false) n 0, _, rfl, stdPsi_unitPsi (orthFrame_stdSpace _ n n 0)⟩
