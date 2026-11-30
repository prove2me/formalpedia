-- Prove2me | solution 1 for GlobalTheory.BadShare.FirstRows.avg_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:02:57.946113+00:00
-- url     : https://prove2.me/submissions/92333a60-6314-4058-8137-2c77be8b7848

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_94.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependentStatement
import Definitions.hex_99.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialEqOfUpperUnipotentDoubleCosetStatement
import Definitions.hex_37.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRelevantBruhatCellsLevelDatumStatement
import Definitions.hex_54.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankGeOfGenericFreeRowsFirst
import Theorems.hex_74.hex_79.Thm_GlobalTheory_BadShare_FirstRows_inv_mem_of_mul_mem
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_BadShare_FirstRows_InBlock_mul
import Theorems.hex_de.hex_9b.Thm_GlobalTheory_BadShare_FirstRows_InBlock_inv
import Theorems.hex_18.hex_1a.Thm_GlobalTheory_BadShare_FirstRows_conj_entry
import Theorems.hex_06.hex_61.Thm_GlobalTheory_BadShare_FirstRows_exists_block
import Theorems.hex_41.hex_b7.Thm_GlobalTheory_BadShare_FirstRows_mem_iff_isUp
import Theorems.hex_6a.hex_b1.Thm_GlobalTheory_BadShare_FirstRows_chi_congr
import Theorems.hex_b4.hex_19.Thm_GlobalTheory_BadShare_FirstRows_chi_ne_zero
import Theorems.hex_05.hex_c2.Thm_GlobalTheory_BadShare_FirstRows_mem_blockUp
import Theorems.hex_a4.hex_6c.Thm_GlobalTheory_T_levelDatum_submonoid_chi_mul_unipotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.FirstRows
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
variable {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (GG g N) M)
namespace GlobalTheory.BadShare.FirstRows
theorem _root_.solution {L : Lev g N} (hL : L.sharp = false) {x : M} (hx : ∀ u, IsUp g N u → ρ u x = L.chi u • x)
    {k : ℕ} {w : GG g N} (hw : InBlock k w) {j : GG g N} (hj : IsUp g N j)
    (hk : ∀ a b : Fin N, (a : ℕ) < k → (b : ℕ) = k → j.val a b = 0) :
    ρ j (avg ρ L k x w) = L.chi j • avg ρ L k x w := by
  obtain ⟨h1, hm, -, hc, -⟩ := GlobalTheory.T.levelDatum_submonoid_chi_mul_unipotent g N L
  simp only [mem_iff_isUp hL] at h1 hm hc
  have hi := inv_mem_of_mul_mem _ h1 hm
  obtain ⟨u, hu, hub, hn⟩ := exists_block hj hk
  have hnu : IsUp g N (u⁻¹ * j) := hm _ _ (hi _ hu) hj
  obtain ⟨n, rfl⟩ : ∃ n, j = u * n := ⟨u⁻¹ * j, by simp⟩
  rw [inv_mul_cancel_left] at hn hnu
  have e1 : ρ n (avg ρ L k x w) = L.chi n • avg ρ L k x w := by
    unfold avg
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hh : InBlock k (v * w) := InBlock.mul _ _ (mem_blockUp.1 hv).2 hw
    generalize v * w = h at hh
    have hc' := conj_entry hh hn
    have hup : IsUp g N (h⁻¹ * (n * h)) :=
      ⟨fun a => by rw [hc' a a (by omega)]; exact hnu.1 a,
        fun a b hab => by
          have : (b : ℕ) < a := hab
          rw [hc' a b (by omega)]; exact hnu.2 a b hab⟩
    have hchi : L.chi (h⁻¹ * (n * h)) = L.chi n := chi_congr hL fun a b hab => hc' a b (by omega)
    have : ρ n (ρ h x) = ρ h (ρ (h⁻¹ * (n * h)) x) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel_left]
    rw [map_smul, this, hx _ hup, hchi, map_smul, smul_comm]
  have e2 : ρ u (avg ρ L k x w) = L.chi u • avg ρ L k x w := by
    unfold avg
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_bijective (fun v => u * v) (Group.mulLeft_bijective u) ?_ ?_
    · intro v
      simp only [mem_blockUp]
      refine ⟨fun h => ⟨hm _ _ hu h.1, InBlock.mul _ _ hub h.2⟩, fun h => ?_⟩
      have := And.intro (hm _ _ (hi _ hu) h.1) (InBlock.mul _ _ hub.inv h.2)
      rwa [inv_mul_cancel_left] at this
    · intro v hv
      rw [map_smul, ← Module.End.mul_apply, ← map_mul, mul_assoc, hc _ _ hu (mem_blockUp.1 hv).1, smul_smul,
        mul_inv, mul_inv_cancel_left₀ (chi_ne_zero L u)]
  rw [map_mul, Module.End.mul_apply, e1, map_smul, e2, smul_smul, hc _ _ hu hnu, mul_comm]
end GlobalTheory.BadShare.FirstRows
