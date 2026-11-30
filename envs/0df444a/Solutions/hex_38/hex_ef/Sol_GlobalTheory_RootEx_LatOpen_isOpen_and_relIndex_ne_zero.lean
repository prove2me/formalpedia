-- Prove2me | solution 1 for GlobalTheory.RootEx.LatOpen.isOpen_and_relIndex_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:34:51.302915+00:00
-- url     : https://prove2.me/submissions/ab6bec31-1220-4af0-bf8b-18e3fa0608f0

import Mathlib
import Definitions.hex_45.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledBasisMemChainLattice
import Definitions.hex_64.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenAndRelIndexNeZero
import Theorems.hex_7f.hex_a1.Thm_GlobalTheory_RootEx_LatOpen_isOpen_of_span_eq_top
import Theorems.hex_f1.hex_70.Thm_GlobalTheory_RootEx_LatOpen_isCompact_stdLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms GlobalTheory.RootEx.UnfoldShape
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.LatOpen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type}
namespace GlobalTheory.RootEx.LatOpen
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Submodule 𝒪[k] (ι → k)) (hL : Submodule.IsLattice k L) :
    IsOpen (L : Set (ι → k)) ∧ L.toAddSubgroup.relIndex (stdLat k ι).toAddSubgroup ≠ 0 := by
  have ho := isOpen_of_span_eq_top L hL.span_eq_top
  refine ⟨ho, ?_⟩
  haveI : CompactSpace (stdLat k ι).toAddSubgroup :=
    isCompact_iff_compactSpace.1 (isCompact_stdLat (k := k) (ι := ι))
  haveI : Finite ((stdLat k ι).toAddSubgroup ⧸
      L.toAddSubgroup.addSubgroupOf (stdLat k ι).toAddSubgroup) :=
    AddSubgroup.quotient_finite_of_isOpen _ (ho.preimage continuous_subtype_val)
  exact AddSubgroup.index_ne_zero_of_finite
end GlobalTheory.RootEx.LatOpen
