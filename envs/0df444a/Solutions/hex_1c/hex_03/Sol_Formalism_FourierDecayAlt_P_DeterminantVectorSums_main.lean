-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.DeterminantVectorSums.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:11:43.903572+00:00
-- url     : https://prove2.me/submissions/0c8e232f-89e0-48a9-a6bc-e8f72e55ed86

import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_45.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorExpansion
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Definitions.hex_a4.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarSumLemmas
import Theorems.hex_2b.hex_b0.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_detVecR
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_bc.hex_c6.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_decomp
import Theorems.hex_c0.hex_23.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_EE_apply
import Theorems.hex_12.hex_38.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_MM_apply
import Theorems.hex_05.hex_bd.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_EE_mem
import Theorems.hex_cb.hex_49.Thm_Formalism_FourierDecayAlt_P_QuantumMinorCommutation_skip_one_eq_succAbove
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_6e.hex_77.Thm_Formalism_FourierDecayAlt_P_Qx6_skip_one_eq_succAbove
import Theorems.hex_c2.hex_a2.Thm_Formalism_FourierDecayAlt_Qr_mem_CapSp
import Theorems.hex_2a.hex_78.Thm_PI_QnCovHatW_skip_one_eq_succAbove
import Theorems.hex_26.hex_3c.Thm_PI_QnZeroLevelWork_skip_one_eq_succAbove


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.DeterminantVectorSums
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
variable {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ} (E : Fin (N + 1) → Fin (N + 1) → Module.End ℂ V)
namespace Formalism.FourierDecayAlt.P.DeterminantVectorSums
theorem _root_.solution (hQ : QminorPoly) (hPV : PolyVanish) (y : Fin (N + 1) → Module.End ℂ V) (hE : GlRel E) (hy : IsVec E y)
    (m : Fin (N + 1) → ℂ) (hm : Function.Injective m) (v : V) (hv : v ∈ CapSp E m) :
    ∃ Φ : Fin (N + 1) → Fin (N + 1) → V,
      (∀ x, ∑ i, Φ i x = y x v) ∧
      (∀ i x, Φ i x ∈ CapSp E (Function.update m i (m i - 1))) ∧
      ∀ (i x : Fin (N + 1)) (u : ℂ),
        ∑ l : Fin (N + 1), ((-1 : ℂ) ^ ((x : ℕ) + (l : ℕ))) • qminor (t := N) E (skip1 x) (skip1 l) (u - 1) (Φ i l) =
          (∏ j ∈ Finset.univ.erase i, (u + m j)) • Φ i x := by
  choose cf hcf using fun j l : Fin (N + 1) => hQ (Module.End ℂ V) (N + 1) N E j.succAbove l.succAbove
  have hMM : ∀ u : ℂ, ∑ s ∈ range (N + 1), u ^ s • MM (fun j l => ((-1 : ℂ) ^ ((j : ℕ) + (l : ℕ))) • cf j l s) =
      MM (Tch E u) := by
    intro u
    refine LinearMap.ext (fun x => ?_)
    funext j
    rw [MM_apply, LinearMap.sum_apply, Finset.sum_apply]
    simp only [LinearMap.smul_apply, Pi.smul_apply, MM_apply, Tch, hcf, Finset.smul_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun s _ => ?_))
    rw [smul_comm]
  have hv' := mem_CapSp.1 hv
  have hK : ∀ x ∈ Gd E v, (-((2 : ℂ) • (1 : Module.End ℂ (Fin (N + 1) → V)) + EE E)) x ∈ Gd E v := by
    intro x hx
    rw [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply]
    exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (EE_mem E hE v x hx))
  have hstar : ∀ x ∈ Gd E v, ∀ u : ℂ,
      (∑ s ∈ range (N + 1), u ^ s • MM (fun j l => ((-1 : ℂ) ^ ((j : ℕ) + (l : ℕ))) • cf j l s))
        (u • x - (-((2 : ℂ) • (1 : Module.End ℂ (Fin (N + 1) → V)) + EE E)) x) = (∏ j, (u - (-1 - m j))) • x := by
    rintro x ⟨z, hz, hx⟩ u
    rw [hMM]
    funext j
    have h1 := congrArg (fun T : Module.End ℂ V => T v) (star E hE z hz (u + 1) j)
    simp only [add_sub_cancel_right, LinearMap.sum_apply, Module.End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, hv' (u + 1), map_smul] at h1
    rw [MM_apply, Pi.smul_apply, hx j]
    have h2 : cpol m (u + 1) = ∏ j, (u - (-1 - m j)) := by
      unfold cpol
      exact Finset.prod_congr rfl (fun j _ => by ring)
    rw [← h2, ← h1]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    congr 1
    simp only [Pi.sub_apply, Pi.smul_apply, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, Pi.neg_apply, Pi.add_apply, EE_apply, hx]
    rw [sub_neg_eq_add, ← add_assoc, ← add_smul]
    congr 2
    ring
  have hr : Function.Injective (fun j => -1 - m j) := by
    intro a b hab
    exact hm (by simpa using hab)
  obtain ⟨Φ, hΦG, hΦs, hΦ⟩ := decomp hPV (Gd E v) _ hK _ N (fun j => -1 - m j) hr hstar (fun l => y l v) ⟨y, hy, fun _ => rfl⟩
  have h3 : ∀ (i x : Fin (N + 1)) (u : ℂ), ∑ l, Tch E (u - 1) x l (Φ i l) = (∏ j ∈ Finset.univ.erase i, (u + m j)) • Φ i x := by
    intro i x u
    have := congrFun (hΦ i (u - 1)) x
    rw [hMM, MM_apply, Pi.smul_apply] at this
    rw [this]
    congr 1
    exact Finset.prod_congr rfl (fun j _ => by ring)
  refine ⟨Φ, fun x => ?_, fun i x => ?_, fun i x u => ?_⟩
  · have := congrFun hΦs x
    rwa [Finset.sum_apply] at this
  · obtain ⟨z, hz, hx⟩ := hΦG i
    rw [mem_CapSp]
    intro w
    have h4 := congrArg (fun T : Module.End ℂ V => T v) (detVecR E hE z hz w x)
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, hv' w, map_smul, ← hx] at h4
    rw [h4, h3, ← sub_smul]
    congr 1
    unfold cpol
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i), ← Finset.mul_prod_erase univ (fun j => w + Function.update m i (m i - 1) j) (Finset.mem_univ i),
      Function.update_self]
    have h5 : ∏ j ∈ univ.erase i, (w + Function.update m i (m i - 1) j) = ∏ j ∈ univ.erase i, (w + m j) :=
      Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [h5]
    ring
  · rw [← h3]
    simp only [QuantumMinorCommutation.skip_one_eq_succAbove]
    rfl
end Formalism.FourierDecayAlt.P.DeterminantVectorSums
