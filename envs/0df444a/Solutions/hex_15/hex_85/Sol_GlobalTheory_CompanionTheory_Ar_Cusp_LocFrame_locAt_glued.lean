-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.locAt_glued
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:19:14.821953+00:00
-- url     : https://prove2.me/submissions/56d2e33f-f1be-4b30-8c90-c9e83bb9b531

import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_28.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeLocalization
import Theorems.hex_bf.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_locAt_locAt
import Theorems.hex_a5.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_locAt_mono
import Theorems.hex_b3.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_exists_smul_mem_locAt_frame
import Theorems.hex_cd.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_finite_notMem_locAt_frame
import Theorems.hex_66.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_locAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
theorem _root_.solution (L : Type) [Field L] [NumberField L] (n : ℕ)
    (T : FinitePlace L → Matrix (Fin n) (Fin n) L) (hdet : ∀ v, (T v).det ≠ 0)
    (hfin : {v : FinitePlace L | ¬ UnitAt v (T v)}.Finite) (v : FinitePlace L) :
    locAt v (glued T) = locAt v (frame (T v)) := by
  classical
  refine le_antisymm ?_ fun x hx => ?_
  · have h : glued T ≤ locAt v (frame (T v)) := iInf_le _ v
    exact (locAt_mono v h).trans (locAt_locAt v _).le
  · have hone : (1 : 𝓞 L) ∉ v.maximalIdeal.asIdeal := fun h =>
      v.maximalIdeal.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
    have hex : ∀ w : FinitePlace L, ∃ t : 𝓞 L, t ∉ v.maximalIdeal.asIdeal ∧
        (w ≠ v → t • x ∈ locAt w (frame (T w))) := fun w => by
      by_cases hw : w = v
      · exact ⟨1, hone, fun h => absurd hw h⟩
      · obtain ⟨t, ht, h⟩ := exists_smul_mem_locAt_frame hw (hdet w) x
        exact ⟨t, ht, fun _ => h⟩
    choose τ hτ hτ' using hex
    let S : Finset (FinitePlace L) := (finite_notMem_locAt_frame hfin x).toFinset.erase v
    refine mem_locAt.2 ⟨∏ w ∈ S, τ w, fun h => ?_, ?_⟩
    · obtain ⟨w, -, hw⟩ := (Ideal.IsPrime.prod_mem_iff (hp := v.maximalIdeal.isPrime)).1 h
      exact hτ w hw
    · refine Submodule.mem_iInf _ |>.2 fun w => ?_
      by_cases hw : w ∈ S
      · rw [← Finset.mul_prod_erase S τ hw, mul_comm, mul_smul]
        exact Submodule.smul_mem _ _ (hτ' w (Finset.ne_of_mem_erase hw))
      · refine Submodule.smul_mem _ _ ?_
        by_cases hv : w = v
        · rw [hv]; exact hx
        · by_contra hc
          exact hw (Finset.mem_erase.2 ⟨hv, (Set.Finite.mem_toFinset _).2 hc⟩)
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
