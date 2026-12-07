-- Prove2me | solution 2 for UpperTheory.V.Cm.archEq_toL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:27.044283+00:00
-- url     : https://prove2.me/submissions/b98dc95e-ca55-46bc-9b4c-0cd1ed6d11ce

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
