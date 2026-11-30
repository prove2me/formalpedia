-- Prove2me | solution 1 for GlobalTheory.HermNbr.sub_mem_of_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:19:02.811801+00:00
-- url     : https://prove2.me/submissions/01aa364d-76f8-4ce3-8a13-dcf7c4a76be5

import Mathlib
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
import Theorems.hex_82.hex_6e.Thm_GlobalTheory_HermNbr_smul_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
namespace GlobalTheory.HermNbr
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {L : Submodule O (Fin r → K)}
    {v v0 : Fin r → K} (hw : ϖ • v ∈ L) (hw0 : ϖ • v0 ∈ L)
    (h : (QuotientAddGroup.mk (⟨ϖ • v, hw⟩ : L.toAddSubgroup) : L.toAddSubgroup ⧸
      (L.map (ϖ • (LinearMap.id : (Fin r → K) →ₗ[O] (Fin r → K)))).toAddSubgroup.addSubgroupOf
        L.toAddSubgroup) = QuotientAddGroup.mk (⟨ϖ • v0, hw0⟩ : L.toAddSubgroup)) :
    v - v0 ∈ L := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  obtain ⟨y, hy, hy'⟩ := h
  have e : ϖ • y = ϖ • (v0 - v) := by
    rw [smul_sub]
    simpa [neg_add_eq_sub] using hy'
  have := smul_injective (K := K) (r := r) hϖ e
  rw [show v - v0 = -(v0 - v) by abel, ← this]
  exact L.neg_mem hy
end GlobalTheory.HermNbr
