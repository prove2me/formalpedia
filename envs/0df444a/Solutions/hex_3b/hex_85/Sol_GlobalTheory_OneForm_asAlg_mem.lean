-- Prove2me | solution 1 for GlobalTheory.OneForm.asAlg_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:27:52.018362+00:00
-- url     : https://prove2.me/submissions/bba22b8e-00a9-451d-8939-ce02e4d0e7f2

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Theorems.hex_28.hex_d1.Thm_GlobalTheory_OneForm_asAlg_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
  {V : Type} [AddCommGroup V] [Module K V]
omit [CharZero K]
namespace GlobalTheory.OneForm
theorem _root_.solution (r : Representation K G V) {Z : Submodule K V} (hZ : ∀ g, ∀ x ∈ Z, r g x ∈ Z)
    (a : MonoidAlgebra K G) {x : V} (hx : x ∈ Z) : r.asAlgebraHom a x ∈ Z := by
  rw [asAlg_eq_sum]
  exact Z.sum_mem fun g _ => Z.smul_mem _ (hZ g x hx)
end GlobalTheory.OneForm
