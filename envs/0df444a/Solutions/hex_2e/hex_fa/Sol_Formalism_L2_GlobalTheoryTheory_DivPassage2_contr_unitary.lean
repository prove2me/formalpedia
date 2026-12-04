-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.contr_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:14:49.677152+00:00
-- url     : https://prove2.me/submissions/0f59df0b-016a-4ba0-a351-b12e8cbca270

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ} (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution {T : Matrix (Fin n) (Fin n) ℂ} (h : Tᴴ * T = 1) : Contr T := by
  intro u
  rw [Formalism.L2.GlobalTheoryTheory.HLatOps.cnorm_mulVec h]
end Formalism.L2.GlobalTheoryTheory.DivPassage2
