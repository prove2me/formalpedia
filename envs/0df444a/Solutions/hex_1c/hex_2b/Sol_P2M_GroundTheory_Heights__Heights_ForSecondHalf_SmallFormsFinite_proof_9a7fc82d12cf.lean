-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_SmallFormsFinite_proof_9a7fc82d12cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:40:40.219139+00:00
-- url     : https://prove2.me/submissions/d2891055-0bdb-444f-ab85-54ac82e3e2a6

import Mathlib
import Definitions.hex_99.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StSmallFormsFinite
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_c3.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRealFormsOnPoints
import Definitions.hex_08.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComplexFormsOnPoints
import Definitions.hex_82.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPrimeComplexRadical
import Definitions.hex_6f.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComplexMinimalPrimesContract
import Definitions.hex_1f.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIndependentModBaseChange
import Definitions.hex_a1.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PSmallFormsFinite
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_ef.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexFormsOnPoints_proof_6c58aa9990e3
import Theorems.hex_c5.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexMinimalPrimesContract_proof_3ede0676b13c
import Theorems.hex_60.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IndependentModBaseChange_proof_06cfd42b5dfb
import Theorems.hex_f8.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PrimeComplexRadical_proof_585253e2adbe
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_e7.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealFormsOnPoints_proof_5191025a2688
import Theorems.hex_3b.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_proof_aee69f51dac1
import Theorems.hex_1f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_secM_fg_90a5475139ae
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace SmallFormsFinite
theorem _root_.solution : SmallFormsFinite.Statement := by
  intro K _ ι _ Ω _ y D hV m R
  classical
  have hRF : RealFormsOnPoints.Statement := RealFormsOnPoints.proof
    (ComplexFormsOnPoints.proof PrimeComplexRadical.proof ComplexMinimalPrimesContract.proof)
    IndependentModBaseChange.proof

  have : CharZero Ω := charZero_of_inj_zero fun n hn => by
    have hmem : (n : ℤ) ∈ (mCoordIdeal y).comap (C : ℤ →+* MRing ι) := by
      show C (n : ℤ) ∈ RingHom.ker (mConeMap y)
      rw [RingHom.mem_ker, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, eq_intCast, Int.cast_natCast,
        ← map_natCast (C : Ω →+* MvPolynomial K Ω), hn, map_zero]
    rw [hV.2.2.1, Ideal.mem_bot] at hmem
    exact_mod_cast hmem
  set d : K → ℕ := fun _ => m with hd
  set N : Submodule ℤ Ω := Submodule.span ℤ {s | ∃ g : MRing ι, IsMultiHomog g d ∧ aeval y g = s} with hN
  have : Module.Finite ℤ N :=
    Module.Finite.iff_fg.mpr ((Submodule.fg_iff_addSubgroup_fg N).mpr (SectionLatticeFinite.secM_fg y d))

  have hrep : ∀ σ ∈ N, ∃ g : MRing ι, IsMultiHomog g d ∧ aeval y g = σ := by
    intro σ hσ
    induction hσ using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, SectionLatticeFinite.homog_zero d, map_zero _⟩
    | add x x' _ _ h h' =>
      obtain ⟨g, hg, rfl⟩ := h
      obtain ⟨g', hg', rfl⟩ := h'
      exact ⟨g + g', SectionLatticeFinite.homog_add hg hg', map_add _ _ _⟩
    | smul n x _ h =>
      obtain ⟨g, hg, rfl⟩ := h
      refine ⟨n • g, fun s hs k => hg s (MvPolynomial.support_smul hs) k, map_zsmul _ _ _⟩
  let b := Module.finBasis ℤ N
  set r := Module.finrank ℤ N
  choose g hg hgy using fun i => hrep (b i) (b i).2
  have hsum : ∀ n : Fin r → ℤ, IsMultiHomog (∑ i, n i • g i) d := by
    intro n s hs k
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    exact hg i s (MvPolynomial.support_smul hi) k
  have hli : LinearIndependent ℤ (fun i => aeval y (g i)) := by
    rw [Fintype.linearIndependent_iff]
    intro n hn
    refine (Fintype.linearIndependent_iff.mp b.linearIndependent) n (Subtype.ext ?_)
    simpa [hgy] using hn

  let G : Fin r → ((Σ k, ι k) → ℂ) → ℂ := fun i z => eval z (map (Int.castRingHom ℂ) (g i))
  let ψ : ((Σ k, ι k) → ℂ) → (Fin r → ℝ) →ₗ[ℝ] ℂ := fun z =>
    ∑ i, (LinearMap.proj i : (Fin r → ℝ) →ₗ[ℝ] ℝ).smulRight (G i z)
  have hψ : ∀ z c, ψ z c = ∑ i, (c i : ℂ) * G i z := by
    intro z c
    simp [ψ, Complex.real_smul]

  obtain ⟨N0, ⟨F0, hF0, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal
    {L : Submodule ℝ (Fin r → ℝ) | ∃ F : Finset ((Σ k, ι k) → ℂ), (↑F ⊆ mcPts (mCoordIdeal y)) ∧
      L = ⨅ z ∈ F, LinearMap.ker (ψ z)} ⟨_, ∅, by simp, rfl⟩
  let Φ : (Fin r → ℝ) →ₗ[ℝ] (F0 → ℂ) := LinearMap.pi fun z => ψ z
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    rw [Submodule.mem_bot]
    refine hRF K ι Ω y (D + 1) d r g hV hg hli c fun z hz => ?_
    have hle : (⨅ w ∈ insert z F0, LinearMap.ker (ψ w)) ≤ ⨅ w ∈ F0, LinearMap.ker (ψ w) :=
      le_iInf₂ fun w hw => iInf₂_le w (Finset.mem_insert_of_mem hw)
    have heq := (eq_of_le_of_not_lt hle (hmin _ ⟨insert z F0, by
      simpa [Set.insert_subset_iff] using ⟨hz, hF0⟩, rfl⟩))
    have hc' : c ∈ ⨅ w ∈ F0, LinearMap.ker (ψ w) := by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      intro w hw
      exact congrFun (LinearMap.mem_ker.mp hc) ⟨w, hw⟩
    rw [← heq] at hc'
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hc'
    rw [← hψ]
    exact hc' z (Finset.mem_insert_self _ _)
  obtain ⟨Kc, -, hK⟩ := Φ.exists_antilipschitzWith hker
  set B : ℝ := ∑ z ∈ F0, |R * (fsH ι).h z ^ m| with hB
  set T : ℝ := Kc * B

  have hbox : ∀ n : Fin r → ℤ, (∀ z ∈ mcPts (mCoordIdeal y),
      ‖∑ i, (n i : ℂ) * G i z‖ ≤ R * (fsH ι).h z ^ m) → ∀ i, |(n i : ℝ)| ≤ T := by
    intro n hn i
    set c : Fin r → ℝ := fun i => (n i : ℝ)
    have hΦ : ‖Φ c‖ ≤ B := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun z => ?_
      have h1 : ‖Φ c z‖ ≤ R * (fsH ι).h z ^ m := by
        have := hn z (hF0 z.2)
        simpa [Φ, hψ, c] using this
      exact h1.trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun z => |R * (fsH ι).h z ^ m|) (fun _ _ => abs_nonneg _) z.2))
    have hc : ‖c‖ ≤ Kc * ‖Φ c‖ := by
      simpa using hK.le_mul_dist c 0
    calc |(n i : ℝ)| = ‖c i‖ := by simp [c]
      _ ≤ ‖c‖ := norm_le_pi_norm c i
      _ ≤ Kc * ‖Φ c‖ := hc
      _ ≤ T := mul_le_mul_of_nonneg_left hΦ Kc.2
  have hfin : (Set.pi Set.univ fun _ : Fin r => Set.Icc (-⌈T⌉) ⌈T⌉).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin.image fun n => ∑ i, n i • aeval y (g i)).subset ?_
  rintro σ ⟨hσ, hsmall⟩
  set n : Fin r → ℤ := fun i => b.repr ⟨σ, hσ⟩ i
  have hσn : aeval y (∑ i, n i • g i) = σ := by
    rw [map_sum]
    simp_rw [map_zsmul, hgy]
    have := congrArg Subtype.val (b.sum_repr ⟨σ, hσ⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this
  have hb := hbox n fun z hz => by
    have := hsmall _ (hsum n) hσn z hz
    simpa [G, map_sum, zsmul_eq_mul] using this
  refine ⟨n, fun i _ => ?_, by simpa [map_sum] using hσn⟩
  have := abs_le.mp (hb i)
  constructor
  · have h := Int.le_ceil T
    exact_mod_cast (show (-(⌈T⌉ : ℝ)) ≤ n i by linarith [this.1])
  · have h := Int.le_ceil T
    exact_mod_cast (show (n i : ℝ) ≤ ⌈T⌉ by linarith [this.2])
end SmallFormsFinite
end GroundTheory.Heights₂.Heights.ForSecondHalf
