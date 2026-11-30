-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality.norm_ptAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:02:10.130984+00:00
-- url     : https://prove2.me/submissions/9aa7c0ec-5d16-4540-a287-e708b50bf048

import Mathlib
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_89.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SubquotientSizeInequality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
open Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type*} [Field K] [NumberField K] [StarRing K]
  {V ι : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Fintype ι] [DecidableEq ι]
omit [StarRing K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [NumberField K]
namespace GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
theorem _root_.solution (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K)
    (y : V) : ‖ptAt b X v y‖ = normAt b X v y := by
  simp [ptAt, normAt, cnorm, EuclideanSpace.norm_eq]
end GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
