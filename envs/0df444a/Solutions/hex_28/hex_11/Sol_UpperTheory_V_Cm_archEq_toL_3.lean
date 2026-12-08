-- Prove2me | solution 3 for UpperTheory.V.Cm.archEq_toL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:49:09.121075+00:00
-- url     : https://prove2.me/submissions/13b6ec3d-d2be-4465-bf7b-bb1618e6e0f6

import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem solution (x : Matrix (Fin a) (Fin a) (Cinf E)) : archEq E a (toL x) = matEq E a x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold archEq; try unfold toL; try unfold matEq; first | rfl | omega | ring | norm_num | simp_all | grind)
