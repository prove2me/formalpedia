-- Prove2me | solution 1 for GlobalTheory.SubZeta.index_span_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:10:49.877905+00:00
-- url     : https://prove2.me/submissions/65cae088-9719-4709-9b02-c693544cc947

import Mathlib
import Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.SubZeta
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) (n : ℕ) :
    (Ideal.span {ϖ ^ n} : Ideal O).toAddSubgroup.index =
      Nat.card (IsLocalRing.ResidueField O) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : (Ideal.span {ϖ ^ (n+1)} : Ideal O).toAddSubgroup ≤
        (Ideal.span {ϖ ^ n} : Ideal O).toAddSubgroup := by
      intro x hx
      exact (Ideal.span_singleton_le_span_singleton.mpr (Dvd.intro _ (pow_succ ϖ n).symm)) hx
    rw [← AddSubgroup.relIndex_mul_index hle, ih, pow_succ (Nat.card (IsLocalRing.ResidueField O)) n, mul_comm]
    congr 1
    let f : O →+ O := AddMonoidHom.mulLeft (ϖ ^ n)
    have hr : f.range = (Ideal.span {ϖ ^ n} : Ideal O).toAddSubgroup := by
      ext x
      simp [f, Ideal.mem_span_singleton', mul_comm]
    rw [← hr, ← AddSubgroup.index_comap]
    have hc : (Ideal.span {ϖ ^ (n+1)} : Ideal O).toAddSubgroup.comap f =
        (IsLocalRing.maximalIdeal O).toAddSubgroup := by
      ext x
      simp only [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, f, AddMonoidHom.coe_mulLeft]
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.mem_span_singleton,
        Ideal.mem_span_singleton, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hϖ.ne_zero)]
    rw [hc]
    rfl
end GlobalTheory.SubZeta
