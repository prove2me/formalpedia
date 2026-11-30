-- Prove2me | solution 1 for UpperTheory.V.Cm.archEq_toL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:04:43.455267+00:00
-- url     : https://prove2.me/submissions/55cdef7e-d5c2-4c57-972b-766e9d3a938a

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
namespace UpperTheory.V.Cm
theorem _root_.solution (x : Matrix (Fin a) (Fin a) (Cinf E)) : archEq E a (toL x) = matEq E a x := rfl
end UpperTheory.V.Cm
