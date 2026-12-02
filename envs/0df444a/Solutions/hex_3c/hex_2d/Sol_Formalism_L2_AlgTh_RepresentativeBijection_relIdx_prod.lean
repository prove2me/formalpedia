-- Prove2me | solution 1 for Formalism.L2.AlgTh.RepresentativeBijection.relIdx_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:53:53.584268+00:00
-- url     : https://prove2.me/submissions/7516fc47-3474-4901-83dd-5c81cbdb247c

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_df.hex_be.Thm_Formalism_L2_AlgTh_RepresentativeBijection_relIdx_eq_card
import Theorems.hex_e9.hex_37.Thm_Formalism_L2_AlgTh_RepresentativeBijection_reps_prod
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators ComplexConjugate
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
namespace RepresentativeBijection
section Reps
variable {V : Type} [AddCommGroup V]
end Reps
private theorem exists_isReps_of_relIdx_ne_zero {V : Type} [AddCommGroup V] {A B : AddSubgroup V}
    (hAB : relIdx A B ≠ 0) : ∃ S : Finset V, IsReps A B S := by
  classical
  have hfin : Finite (B ⧸ A.addSubgroupOf B) := Nat.finite_of_card_ne_zero hAB
  have := Fintype.ofFinite (B ⧸ A.addSubgroupOf B)
  choose r hr using (QuotientAddGroup.mk_surjective :
    Function.Surjective (QuotientAddGroup.mk : B → B ⧸ A.addSubgroupOf B))
  refine ⟨Finset.univ.image fun q => ((r q : B) : V), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact (r q).2
  · intro x hx y hy hxy
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hy
    have hqq : q = q' := by
      rw [← hr q, ← hr q', QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
        AddSubgroup.coe_neg]
      have h' := A.neg_mem hxy
      rwa [neg_sub, sub_eq_neg_add] at h'
    rw [hqq]
  · intro y hy
    refine ⟨(r (QuotientAddGroup.mk ⟨y, hy⟩) : V), Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
    have h' := hr (QuotientAddGroup.mk ⟨y, hy⟩)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
      AddSubgroup.coe_neg] at h'
    rwa [neg_add_eq_sub] at h'
section Slices
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] (e : M' ≃ M × I)
variable [DecidableEq I]
variable (H : Sesq (M → ℂ)) (H' : Sesq (M' → ℂ)) (hHd : ∀ x y, H' x y = ∑ i, H (sl e i x) (sl e i y))
include hHd
end Slices
section Std
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] [DecidableEq M] [DecidableEq M'] (e : M' ≃ M × I)
end Std
section Pow
variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [Fintype I] [DecidableEq I]
end Pow
end RepresentativeBijection
open RepresentativeBijection
end Formalism.L2.AlgTh
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.RepresentativeBijection
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] (e : M' ≃ M × I)
variable [DecidableEq I]
namespace Formalism.L2.AlgTh.RepresentativeBijection
theorem _root_.solution {A B : AddSubgroup (M → ℂ)} (hAB : relIdx A B ≠ 0) :
    relIdx (prodSub e A) (prodSub e B) = relIdx A B ^ Fintype.card I := by
  obtain ⟨S, hS⟩ := exists_isReps_of_relIdx_ne_zero hAB
  obtain ⟨S', hS', hcard, -⟩ := reps_prod e hS
  rw [relIdx_eq_card hS', relIdx_eq_card hS, hcard]
end Formalism.L2.AlgTh.RepresentativeBijection
