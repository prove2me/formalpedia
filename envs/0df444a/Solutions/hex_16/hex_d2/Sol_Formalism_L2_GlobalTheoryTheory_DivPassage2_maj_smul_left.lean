-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.maj_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:10:14.427282+00:00
-- url     : https://prove2.me/submissions/1ffca00b-0d85-4bb4-a188-d5af94f4c87a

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}
  (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution (v : InfinitePlace K) (a : K) (x y : Fin n → K) :
    majAt (Pi.basisFun K (Fin n)) X v (a • x) y =
      starRingEnd ℂ (v.embedding a) * majAt (Pi.basisFun K (Fin n)) X v x y :=
  (Formalism.L2.GlobalTheoryTheory.HLatOps.isSesq_maj (Pi.basisFun K (Fin n)) X v).2.2.1 a x y
end Formalism.L2.GlobalTheoryTheory.DivPassage2
