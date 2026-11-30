-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_core_be858ea49524
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:56:08.759134+00:00
-- url     : https://prove2.me/submissions/db4713ec-38af-4adc-89dc-a179e32d248e

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
import Theorems.hex_df.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tupleOfList_cons_d1778116f50f
import Theorems.hex_f6.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_mInt_perm_56f302fe2d48
import Theorems.hex_4c.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_isPotential_tupleOfList_3a5216c536f0
import Theorems.hex_7f.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_pot_replicate_7a8c2ea6ce9b
import Theorems.hex_74.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_pot_append_8d2a0402b9e6
import Theorems.hex_5d.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tele_d0adaba38ddc
import Theorems.hex_93.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_dsum_swap_6f36eb30c431
import Theorems.hex_6f.hex_18.Thm_ReciprocityTheory_AnForm_M_byPartsSymm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_f8.hex_97.Thm_ReciprocityTheory_AnForm_M_st_smooth_continuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
variable {X : Type} [TopologicalSpace X]
variable [CompactSpace X] [T2Space X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
theorem _root_.solution {e : ℕ} (A : FinHolAtlas (e + 1) X) (a p q : LocPot X) (u v : X → ℝ)
    (ha : IsPotential A a) (hp : IsPotential A p) (hq : IsPotential A q) (hu : A.Smooth u)
    (hv : A.Smooth v) (hpu : ∀ z y, p.φ z y = a.φ z y + u y)
    (hqv : ∀ z y, q.φ z y = a.φ z y + v y) :
    (∑ k ∈ range (e + 1 + 1),
        mInt A (tupleOfList (e + 1) (List.replicate k p ++ List.replicate (e + 1 - k) a)) u) -
      (∑ k ∈ range (e + 1 + 1),
        mInt A (tupleOfList (e + 1) (List.replicate k q ++ List.replicate (e + 1 - k) a)) v) =
      ∑ k ∈ range (e + 1 + 1),
        mInt A (tupleOfList (e + 1) (List.replicate k p ++ List.replicate (e + 1 - k) q))
          (fun z => u z - v z) := by
  have cu := st_smooth_continuous A hu
  have cv := st_smooth_continuous A hv
  have S1 : ∀ k ∈ range (e + 1 + 1),
      mInt A (tupleOfList (e + 1) (List.replicate k p ++ List.replicate (e + 1 - k) q)) u =
        mInt A (tupleOfList (e + 1) (List.replicate k p ++ List.replicate (e + 1 - k) a)) u +
        ∑ j ∈ range (e + 1 - k), mInt A (tupleOfList (e + 1) (LocPot.ofFun v ::
          (List.replicate k p ++ List.replicate j q ++ List.replicate (e + 1 - k - 1 - j) a))) u := by
    intro k hk
    rw [mem_range] at hk
    exact tele A ha hq hv hqv _ (pot_replicate A hp k) (e + 1 - k) (by simp; omega) u cu
  have S2 : ∀ k ∈ range (e + 1 + 1),
      mInt A (tupleOfList (e + 1) (List.replicate k q ++ List.replicate (e + 1 - k) p)) v =
        mInt A (tupleOfList (e + 1) (List.replicate k q ++ List.replicate (e + 1 - k) a)) v +
        ∑ j ∈ range (e + 1 - k), mInt A (tupleOfList (e + 1) (LocPot.ofFun u ::
          (List.replicate k q ++ List.replicate j p ++ List.replicate (e + 1 - k - 1 - j) a))) v := by
    intro k hk
    rw [mem_range] at hk
    exact tele A ha hp hu hpu _ (pot_replicate A hq k) (e + 1 - k) (by simp; omega) v cv
  have S3 : ∀ k j, k + j < e + 1 →
      mInt A (tupleOfList (e + 1) (LocPot.ofFun u ::
          (List.replicate k q ++ List.replicate j p ++ List.replicate (e + 1 - k - 1 - j) a))) v =
        mInt A (tupleOfList (e + 1) (LocPot.ofFun v ::
          (List.replicate j p ++ List.replicate k q ++ List.replicate (e + 1 - j - 1 - k) a))) u := by
    intro k j hkj
    have hL : ∀ x ∈ List.replicate k q ++ List.replicate j p ++ List.replicate (e + 1 - k - 1 - j) a,
        IsPotential A x :=
      pot_append A (pot_append A (pot_replicate A hq k) (pot_replicate A hp j)) (pot_replicate A ha _)
    have h1 := byPartsSymm A u v hu hv _ (isPotential_tupleOfList (n := e) A hL)
    rw [tupleOfList_cons, ← h1, ← tupleOfList_cons, show e + 1 - j - 1 - k = e + 1 - k - 1 - j by omega]
    refine mInt_perm A (List.Perm.cons _ (List.perm_append_comm.append_right _)) ?_ u
    simp only [List.length_cons, List.length_append, List.length_replicate]
    omega
  have lin : ∀ L : List (LocPot X), (∀ x ∈ L, IsPotential A x) →
      mInt A (tupleOfList (e + 1) L) (fun z => u z - v z) =
        mInt A (tupleOfList (e + 1) L) u - mInt A (tupleOfList (e + 1) L) v := by
    intro L hL
    have hΦ := isPotential_tupleOfList (n := e + 1) A hL
    have h := mIntLinear A _ hΦ (-1) v u (mIntegrableCont A _ hΦ v cv)
      (mIntegrableCont A _ hΦ u cu)
    have hfun : (fun z => u z - v z) = fun z => -1 * v z + u z := by
      funext z
      ring
    rw [hfun, h]
    ring
  have S5 : ∑ k ∈ range (e + 1 + 1),
      mInt A (tupleOfList (e + 1) (List.replicate k p ++ List.replicate (e + 1 - k) q)) v =
      ∑ k ∈ range (e + 1 + 1),
      mInt A (tupleOfList (e + 1) (List.replicate k q ++ List.replicate (e + 1 - k) p)) v := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [show e + 1 + 1 - 1 - k = e + 1 - k by omega, show e + 1 - (e + 1 - k) = k by omega]
    refine mInt_perm A List.perm_append_comm ?_ v
    simp only [List.length_append, List.length_replicate]
    omega
  have T : ∑ k ∈ range (e + 1 + 1), ∑ j ∈ range (e + 1 - k),
      mInt A (tupleOfList (e + 1) (LocPot.ofFun u ::
        (List.replicate k q ++ List.replicate j p ++ List.replicate (e + 1 - k - 1 - j) a))) v =
      ∑ k ∈ range (e + 1 + 1), ∑ j ∈ range (e + 1 - k),
      mInt A (tupleOfList (e + 1) (LocPot.ofFun v ::
        (List.replicate k p ++ List.replicate j q ++ List.replicate (e + 1 - k - 1 - j) a))) u := by
    refine Eq.trans ?_ (dsum_swap (e + 1) (fun k j => mInt A (tupleOfList (e + 1) (LocPot.ofFun v ::
        (List.replicate k p ++ List.replicate j q ++ List.replicate (e + 1 - k - 1 - j) a))) u)).symm
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj => ?_
    rw [mem_range] at hk hj
    exact S3 k j (by omega)
  rw [Finset.sum_congr rfl fun k _ => lin _ (pot_append A (pot_replicate A hp k)
      (pot_replicate A hq _)), Finset.sum_sub_distrib, S5, Finset.sum_congr rfl S1,
    Finset.sum_congr rfl S2, Finset.sum_add_distrib, Finset.sum_add_distrib, T]
  ring
end GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
