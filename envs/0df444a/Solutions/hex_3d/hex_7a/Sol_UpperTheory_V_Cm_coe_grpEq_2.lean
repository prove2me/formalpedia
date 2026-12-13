-- Prove2me | solution 2 for UpperTheory.V.Cm.coe_grpEq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:47.529975+00:00
-- url     : https://prove2.me/submissions/847f14e5-80e9-4463-b00d-ac6aa7d7cddc

import Mathlib
import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Theorems.hex_43.hex_77.Thm_UpperTheory_V_Fb_coe_grpEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Fb.coe_grpEq


set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
theorem solution (y : GL (Fin a) (Cinf E)) :
    (((grpEq E a y : archGroup E a) : (ArchMatrix E a)ˣ) : ArchMatrix E a) = matEq E a y.val := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold ArchMatrix; try unfold matEq; try unfold y.val; first | rfl | simp_all | ring | omega | grind | aesop)
