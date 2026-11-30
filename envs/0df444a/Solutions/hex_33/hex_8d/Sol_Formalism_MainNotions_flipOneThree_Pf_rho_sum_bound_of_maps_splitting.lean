-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.rho_sum_bound_of_maps_splitting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:20:30.630452+00:00
-- url     : https://prove2.me/submissions/e4f101bd-2b12-4449-bd3e-6e9346c006f4

import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
import Definitions.hex_c8.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoSumBoundOfMapsSplitting
import Theorems.hex_81.hex_69.Thm_Formalism_MainNotions_flipOneThree_Pf_vLEO_pow_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_45.hex_07.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_p_eq
import Theorems.hex_3f.hex_27.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_p_ne
import Theorems.hex_55.hex_0c.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_p_not_unit
import Theorems.hex_7b.hex_2b.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_w_ne
import Theorems.hex_20.hex_8f.Thm_Formalism_MainNotions_flipOneThree_Pf_be_Re
import Theorems.hex_37.hex_30.Thm_Formalism_MainNotions_flipOneThree_Pf_be_sum
import Theorems.hex_21.hex_55.Thm_Formalism_MainNotions_flipOneThree_Pf_be_sum_left
import Theorems.hex_3e.hex_16.Thm_Formalism_MainNotions_flipOneThree_Pf_vLEO_mono
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hM : RhoSumLatticeMaps) (hBS : BlockSplit) : RhoSumLowerBoundEdge := by
  classical
  intro p n' R m hm TT a A B hdeg t c D X e he hD hρ
  obtain ⟨io, pr, hsum, hST⟩ := hM p n' R m hm TT a A B hdeg
  obtain ⟨n, hXn, hfac⟩ := hρ
  set Jf := Fintype.piFinset (fun s : TT => Finset.range (min (A s) (B s) + 1)) with hJf
  rcases hfac with h0 | ⟨x, y, hx, hy, z, Mat, hz, hvz, hG⟩
  · subst h0
    refine ⟨fun _ => 0, fun j _ => Or.inl rfl, ?_⟩
    simpa using hXn
  generalize hu : TT.card * ⌈((m : ℝ) + 2) * lgA p a m⌉₊ = u at hST
  have hp0 : (p : R.Kf) ≠ 0 := by
    rw [R.p_eq]; exact pow_ne_zero _ R.w_ne
  have hinj : Function.Injective (algebraMap R.O R.Kf) := by
    have := R.std.1.frac_O
    exact IsFractionRing.injective R.O R.Kf
  let lamj : (TT → ℕ) → Fin n' → Fin (m + 1) → ℤ := fun j => flatW m (fun s => A s - j s) (fun s => B s - j s)
  let xs : ∀ j : TT → ℕ, Fin n → Vsp R.Kf (lamj j) := fun j i => ((p : R.Kf) ^ u) • pr j (x i)
  let ys : ∀ j : TT → ℕ, Fin n → Module.Dual R.Kf (Vsp R.Kf (lamj j)) := fun j l =>
    ((p : R.Kf) ^ (((2 * u : ℕ) : ℤ) + AHH TT (ex A) (ex B) - Ar 1 (lamj j))) • (y l ∘ₗ io j)
  have hxs : ∀ j ∈ Jf, ∀ i, xs j i ∈ CCL R (lamj j) t c e := fun j hj i => (hST t c e he j hj).1 _ (hx i)
  have hys : ∀ j ∈ Jf, ∀ l, ys j l ∈ CCL' R (lamj j) t c e := fun j hj l => (hST t c e he j hj).2 _ (hy l)
  have hkey : ∀ j i l, be p 1 (lamj j) (xs j i) (ys j l) =
      (p : R.Kf) ^ (3 * u) * beHH (m := m) p TT (ex A) (ex B) (io j (pr j (x i))) (y l) := by
    intro j i l
    show (((p : R.Kf) ^ (((2 * u : ℕ) : ℤ) + AHH TT (ex A) (ex B) - Ar 1 (lamj j))) • (y l ∘ₗ io j))
      (((p : R.Kf) ^ Ar 1 (lamj j)) • (((p : R.Kf) ^ u) • pr j (x i))) =
      (p : R.Kf) ^ (3 * u) * (y l) (((p : R.Kf) ^ AHH TT (ex A) (ex B)) • io j (pr j (x i)))
    rw [LinearMap.smul_apply, map_smul, map_smul, map_smul, LinearMap.comp_apply]
    simp only [smul_eq_mul]
    have hc : (p : R.Kf) ^ (((2 * u : ℕ) : ℤ) + AHH TT (ex A) (ex B) - Ar 1 (lamj j)) *
        ((p : R.Kf) ^ Ar 1 (lamj j) * (p : R.Kf) ^ u) = (p : R.Kf) ^ (3 * u) * (p : R.Kf) ^ AHH TT (ex A) (ex B) := by
      rw [← zpow_natCast (p : R.Kf) u, ← zpow_natCast (p : R.Kf) (3 * u), ← zpow_add₀ hp0, ← zpow_add₀ hp0,
        ← zpow_add₀ hp0]
      congr 1
      push_cast
      ring
    linear_combination (y l) (io j (pr j (x i))) * hc
  have hint : ∀ (j : Jf) (i l : Fin n), ∃ g : R.O, be p 1 (lamj j) (xs j i) (ys j l) = algebraMap R.O R.Kf g :=
    fun j i l => be_Re R (lamj j) e (hxs j j.2 i).1.2 (hys j j.2 l).1.2
  choose g hg using hint
  let Aj : Jf → Matrix (Fin n) (Fin n) R.O := fun j => (Matrix.of (g j)) * Mat
  have hz' : (p : R.O) ^ (3 * u) * z ≠ 0 := mul_ne_zero (pow_ne_zero _ R.p_ne) hz
  have hsumA : ∑ j, Aj j = ((p : R.O) ^ (3 * u) * z) • (1 : Matrix (Fin n) (Fin n) R.O) := by
    ext i k
    apply hinj
    rw [Matrix.sum_apply, map_sum]
    have e1 : ∀ j : Jf, algebraMap R.O R.Kf (Aj j i k) =
        ∑ l, (p : R.Kf) ^ (3 * u) * beHH (m := m) p TT (ex A) (ex B) (io j (pr j (x i))) (y l) *
          algebraMap R.O R.Kf (Mat l k) := by
      intro j
      simp only [Aj, Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, ← hg, hkey]
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ l, ∑ j : Jf, (p : R.Kf) ^ (3 * u) * beHH (m := m) p TT (ex A) (ex B) (io j (pr j (x i))) (y l) *
          algebraMap R.O R.Kf (Mat l k) =
        (p : R.Kf) ^ (3 * u) * (beHH (m := m) p TT (ex A) (ex B) (x i) (y l) * algebraMap R.O R.Kf (Mat l k)) := by
      intro l
      have e3 : ∑ j : Jf, beHH (m := m) p TT (ex A) (ex B) (io j (pr j (x i))) (y l) =
          beHH (m := m) p TT (ex A) (ex B) (x i) (y l) := by
        rw [Finset.sum_coe_sort Jf (fun j => beHH (m := m) p TT (ex A) (ex B) (io j (pr j (x i))) (y l))]
        unfold beHH
        rw [← map_sum, ← Finset.smul_sum, hsum]
      rw [← e3, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e2]
    rw [← Finset.mul_sum, hG i k, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, map_mul, map_pow, map_natCast]
    · rw [mul_zero, mul_zero, map_zero]
  obtain ⟨ν, hν, hPQ⟩ := hBS R.O Jf n _ hz' Aj hsumA
  choose P Q hPQ' using hPQ
  refine ⟨fun j => if h : j ∈ Jf then ν ⟨j, h⟩ else 0, ?_, ?_⟩
  · intro j hj
    have hjm : j ∈ Jf := Fintype.mem_piFinset.2 fun s => Finset.mem_range.2 (Nat.lt_succ_of_le (hj s))
    have hnj : (if h : j ∈ Jf then ν ⟨j, h⟩ else 0) = ν ⟨j, hjm⟩ := dif_pos hjm
    beta_reduce
    rw [hnj]
    set jj : Jf := ⟨j, hjm⟩ with hjj
    right
    let x' : Fin (ν jj) → Vsp R.Kf (lamj j) := fun a' => ∑ i, algebraMap R.O R.Kf (P jj a' i) • xs j i
    let y' : Fin (ν jj) → Module.Dual R.Kf (Vsp R.Kf (lamj j)) := fun b' => ∑ l, (Mat * Q jj) l b' • ys j l
    have e4 : ∀ a' l', be p 1 (lamj j) (x' a') (y' l') = algebraMap R.O R.Kf ((P jj * Aj jj * Q jj) a' l') := by
      intro a' l'
      show be p 1 (lamj j) (∑ i, algebraMap R.O R.Kf (P jj a' i) • xs j i) (∑ l, (Mat * Q jj) l l' • ys j l) = _
      rw [be_sum_left, Matrix.mul_assoc]
      simp only [be_sum, Matrix.mul_apply, map_sum, map_mul, Aj, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hgj : ∀ l, be p 1 (lamj j) (xs j i) (ys j l) = algebraMap R.O R.Kf (g jj i l) := fun l => hg jj i l
      simp only [hgj]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l1 _ => Finset.sum_congr rfl fun l2 _ => by ring
    refine ⟨x', y', ?_, ?_, (p : R.O) ^ (3 * u) * z, 1, hz', ?_, ?_⟩
    · intro a'
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ _ (hxs j hjm i)
    · intro b'
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hys j hjm l)
    · have h1 := vLEO_pow_mul R.p_ne R.p_not_unit hz (3 * u) hvz
      refine vLEO_mono ?_ h1
      have : ((3 * u : ℕ) : ℝ) ≤ 4 * (TT.card : ℝ) * (⌈((m : ℝ) + 2) * lgA p a m⌉₊ : ℕ) := by
        rw [← hu]; push_cast
        have : (0 : ℝ) ≤ (TT.card : ℝ) * (⌈((m : ℝ) + 2) * lgA p a m⌉₊ : ℕ) := by positivity
        linarith
      linarith
    · intro a' b'
      show ∑ l', be p 1 (lamj j) (x' a') (y' l') * algebraMap R.O R.Kf ((1 : Matrix (Fin (ν jj)) (Fin (ν jj)) R.O) l' b') =
        if a' = b' then algebraMap R.O R.Kf ((p : R.O) ^ (3 * u) * z) else 0
      simp only [e4, hPQ']
      rw [Finset.sum_eq_single b' (fun l' _ hl' => by rw [Matrix.one_apply_ne hl', map_zero, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Matrix.one_apply_eq, map_one, mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
  · have h1 : (∑ j ∈ Jf, (((if h : j ∈ Jf then ν ⟨j, h⟩ else 0 : ℕ)) : ℝ)) = ((∑ j : Jf, ν j : ℕ) : ℝ) := by
      rw [← Finset.sum_coe_sort Jf (fun j => (((if h : j ∈ Jf then ν ⟨j, h⟩ else 0 : ℕ)) : ℝ))]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos j.2]
    rw [h1]
    exact le_trans hXn (by exact_mod_cast hν)
end Formalism.MainNotions.flipOneThree.Pf
