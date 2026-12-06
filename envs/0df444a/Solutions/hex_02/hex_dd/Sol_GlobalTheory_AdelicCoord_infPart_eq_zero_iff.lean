-- Prove2me | solution 1 for GlobalTheory.AdelicCoord.infPart_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:24:32.287585+00:00
-- url     : https://prove2.me/submissions/afc04938-6000-4e7c-86cb-13d903e2e357

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_2c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLinearCoordinatesContinuousKeepParts
import Theorems.hex_92.hex_f5.Thm_GlobalTheory_AdelicCoord_secI_infPart
import Theorems.hex_f0.hex_a1.Thm_GlobalTheory_AdelicCoord_infPart_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (incM)
open GlobalTheory.ThetaTransform
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdelicCoord
variable (D : D7)
namespace GlobalTheory.AdelicCoord
theorem _root_.solution (z : AE D) : infPart D z = 0 ↔ pairA D.host.F 1 0 • z = 0 := by
  constructor
  · intro h; rw [← secI_infPart, h, (secI D).map_zero]
  · intro h; rw [← infPart_smul, h, (infPart D).map_zero]
end GlobalTheory.AdelicCoord
