-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_levi_identity_bfc0bb058e39
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:39:37.091619+00:00
-- url     : https://prove2.me/submissions/b7bd1d4a-36cb-41a7-aa58-9cfdf9f62ae5

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Definitions.hex_fc.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionNormSqExtension
import Theorems.hex_f8.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_decomp_01f7dd7ce7ba
import Theorems.hex_ab.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffOn_Qf_f42954697e37
import Theorems.hex_cc.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffOn_Rf_138b5bfc1fd2
import Theorems.hex_1a.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffOn_Ef_e6c36273a6a0
import Theorems.hex_83.hex_53.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffAt_of_on_ed580d899cad
import Theorems.hex_29.hex_95.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_sumSq_pos_187bc4f4fa4a
import Theorems.hex_0f.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffAt_fs_5c8002062522
import Theorems.hex_3e.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_levi_log_normSq_b49182e99818
import Theorems.hex_08.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_isFlat_Uf_a71405d809d0
import Theorems.hex_53.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_graph_cross_bd3a2ef0a643
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_2e.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_IsFlat_add_a1665cea2ce6
import Theorems.hex_3a.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_QE_pos_1b017449e46e
import Theorems.hex_33.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Rf_pos_1629178e5fdf
import Theorems.hex_22.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_pos_81f7cf726680
import Theorems.hex_b8.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_analyticAt_eval_8accfd5c1d4e
import Theorems.hex_02.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffOn_Sf_53fc3488ec76
import Theorems.hex_82.hex_63.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiff_normSq_eval_b0fe4f855d2f
import Theorems.hex_bc.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_exists_G_ne_f9678be1ddd1
import Theorems.hex_f6.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_isOpen_blockNZ_e75aa211e552
import Theorems.hex_d4.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_leviForm_add_dfeb8eb398b9
import Theorems.hex_9b.hex_35.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_leviForm_congr_726908203b2d
import Theorems.hex_ac.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_leviForm_const_mul_1fcd4004543d
import Theorems.hex_0f.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_leviForm_sub_17606f3553a2
import Theorems.hex_cc.hex_63.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_newL_apply_6e84f555a78d
import Theorems.hex_ed.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_oldL_apply_d58a5a6c7c80
import Theorems.hex_94.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_oldPart_mem_b3b8c6fb1756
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {N : ℕ}
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m : ℕ} {v : Fin N → Ω}
  {d e : (∀ k, ι k) → K → ℕ} {G : (∀ k, ι k) → Fin N → MRing ι} {F : Finset (MRing ι × (K → ℕ))}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution (h₁ : LeviLogFlat.Statement) (h₂ : LeviHolPerturb.Statement)
    (h₃ : LeviCompHol.Statement) (h₄ : LeviFSInvariant.Statement) (hsm : IsSmoothHerm A)
    (hgen : KH.GeneratesOn y (fun k => (m : ℤ) * A.a k) v)
    (he : ∀ c k, (e c k : ℤ) = d c k + m * A.a k) (hG : ∀ c j, IsMultiHomog (G c j) (e c))
    (hGy : ∀ c j, aeval y (G c j) = v j * aeval y (chartMon c (d c)))
    (hF : ∀ p ∈ F, IsMultiHomog p.1 p.2 ∧ p.1 ∈ mCoordIdeal y)
    (hFspan : mCoordIdeal y ≤ Ideal.span ((fun p => p.1) '' (F : Set (MRing ι × (K → ℕ)))))
    {z w : (Σ k, addIdx ι N k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal (addBlock y v)))
    (hw : IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal (addBlock y v)) z w) :
    leviForm (fun z' : (Σ k, addIdx ι N k) → ℂ =>
        Real.log (∑ j, ‖z' ⟨none, j⟩‖ ^ 2) / 2 - Real.log (Sf d G A m F (basePart₂ z')) / 2) z w =
      (m : ℝ) * leviForm (fun x => Real.log (A.h x)) (basePart₂ z) (basePart₂ w) := by
  have hx : basePart₂ z ∈ mcPts (mCoordIdeal y) := oldPart_mem hz
  have hxo : basePart₂ z ∈ blockNZ ι := hx.1
  obtain ⟨c₀, hc₀⟩ : ∃ c : ∀ k, ι k, ∀ k, basePart₂ z ⟨k, c k⟩ ≠ 0 :=
    ⟨fun k => (hxo k).choose, fun k => (hxo k).choose_spec⟩
  have hyc : ∀ k, y ⟨k, c₀ k⟩ ≠ 0 := fun k => y_ne_zero hx (hc₀ k)
  obtain ⟨j₀, hj₀⟩ := exists_G_ne hgen hyc (he c₀) (hG c₀) (hGy c₀) hx hc₀
  have hgan : AnalyticAt ℂ (fun x' (j : Fin N) => ev (G c₀ j) x') (basePart₂ z) :=
    AnalyticAt.pi fun j => analyticAt_eval _ _
  have hgx : (fun j => ev (G c₀ j) (basePart₂ z)) ≠ 0 := fun h => hj₀ (congrFun h j₀)
  have hDg : fderiv ℂ (fun x' (j : Fin N) => ev (G c₀ j) x') (basePart₂ z) (basePart₂ w) =
      fun j => fderiv ℂ (ev (G c₀ j)) (basePart₂ z) (basePart₂ w) := by
    rw [fderiv_pi fun j => (analyticAt_eval _ _).differentiableAt]
    rfl

  have hcr := graph_cross hGy hG c₀ hz hw
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ, lam = z ⟨none, j₀⟩ / ev (G c₀ j₀) (basePart₂ z) := ⟨_, rfl⟩
  have hzl : ∀ j, z ⟨none, j⟩ = lam * ev (G c₀ j) (basePart₂ z) := by
    intro j
    have h1 := (hcr j j₀).1
    rw [hlam]
    field_simp
    linear_combination h1
  have hlam0 : lam ≠ 0 := by
    intro h0
    obtain ⟨j1, hj1⟩ := hz.1 none
    exact hj1 (by rw [hzl j1, h0, zero_mul])
  obtain ⟨mu, hmu⟩ : ∃ mu : ℂ, mu = (w ⟨none, j₀⟩ - lam * fderiv ℂ (ev (G c₀ j₀)) (basePart₂ z) (basePart₂ w)) /
      ev (G c₀ j₀) (basePart₂ z) := ⟨_, rfl⟩
  have hwl : ∀ j, w ⟨none, j⟩ = lam * fderiv ℂ (ev (G c₀ j)) (basePart₂ z) (basePart₂ w) +
      mu * ev (G c₀ j) (basePart₂ z) := by
    intro j
    have h1 := (hcr j j₀).2
    rw [hzl j, hzl j₀] at h1
    rw [hmu]
    field_simp
    linear_combination h1
  have hnewz : newL ι N z = lam • (fun j => ev (G c₀ j) (basePart₂ z)) := by
    funext j
    rw [newL_apply, hzl j]
    rfl
  have hneww : newL ι N w = lam • (fun j => fderiv ℂ (ev (G c₀ j)) (basePart₂ z) (basePart₂ w)) +
      mu • (fun j => ev (G c₀ j) (basePart₂ z)) := by
    funext j
    rw [newL_apply, hwl j]
    rfl
  have hnz : newL ι N z ≠ 0 := by
    obtain ⟨j1, hj1⟩ := hz.1 none
    exact fun h => hj1 (congrFun h j1)

  have hFS := h₄ (Fin N) (fun j => ev (G c₀ j) (basePart₂ z))
    (fun j => fderiv ℂ (ev (G c₀ j)) (basePart₂ z) (basePart₂ w)) lam mu hgx hlam0
  have L1 : leviForm (fun z' : (Σ k, addIdx ι N k) → ℂ => Real.log (∑ j, ‖z' ⟨none, j⟩‖ ^ 2) / 2) z w =
      leviForm (fun u : Fin N → ℂ => Real.log (∑ j, ‖u j‖ ^ 2) / 2) (fun j => ev (G c₀ j) (basePart₂ z))
        (fun j => fderiv ℂ (ev (G c₀ j)) (basePart₂ z) (basePart₂ w)) := by
    have h := h₃ _ _ (newL ι N) (fun u : Fin N → ℂ => Real.log (∑ j, ‖u j‖ ^ 2) / 2) z w
      ((newL ι N).analyticAt z) (contDiffAt_fs hnz)
    rw [(newL ι N).fderiv, hnewz, hneww, hFS] at h
    exact h

  have hSC : ContDiffAt ℝ 2 (Sf d G A m F) (basePart₂ z) := contDiffAt_of_on (contDiffOn_Sf hsm) hxo
  have hSpos := Sf_pos hgen he hG hGy hFspan hxo
  have hlogSC : ContDiffAt ℝ 2 (fun u => Real.log (Sf d G A m F u)) (basePart₂ z) := hSC.log hSpos.ne'
  have L2 : leviForm (fun z' : (Σ k, addIdx ι N k) → ℂ => Real.log (Sf d G A m F (basePart₂ z')) / 2) z w =
      leviForm (fun u => Real.log (Sf d G A m F u)) (basePart₂ z) (basePart₂ w) / 2 := by
    have h := h₃ _ _ (oldL ι N) (fun u => (1 / 2 : ℝ) * Real.log (Sf d G A m F u)) z w ((oldL ι N).analyticAt z)
      (contDiffAt_const.mul hlogSC)
    rw [(oldL ι N).fderiv] at h
    simp only [oldL_apply] at h
    rw [leviForm_const_mul hlogSC] at h
    have e : (fun z' : (Σ k, addIdx ι N k) → ℂ => Real.log (Sf d G A m F (basePart₂ z')) / 2) =
        fun y => (1 / 2 : ℝ) * Real.log (Sf d G A m F (basePart₂ y)) := by
      funext y
      ring
    rw [e, h]
    ring

  have hQC : ContDiffAt ℝ 2 (Qf d G) (basePart₂ z) := contDiffAt_of_on (contDiffOn_Qf d G) hxo
  have hEC : ContDiffAt ℝ 2 (Ef A m F) (basePart₂ z) := contDiffAt_of_on (contDiffOn_Ef hsm m F) hxo
  have hRC : ContDiffAt ℝ 2 (Rf (ι := ι) d) (basePart₂ z) := contDiffAt_of_on (contDiffOn_Rf d) hxo
  have hhC : ContDiffAt ℝ 2 A.h (basePart₂ z) := contDiffAt_of_on hsm hxo
  have hQEpos := QE_pos hgen he hG hGy hFspan hxo
  have hRpos := Rf_pos d hxo
  have hhpos := A.pos _ hxo
  have lQEC : ContDiffAt ℝ 2 (fun u => Real.log (Qf d G u + Ef A m F u)) (basePart₂ z) :=
    (hQC.add hEC).log hQEpos.ne'
  have lRC : ContDiffAt ℝ 2 (fun u => Real.log (Rf d u)) (basePart₂ z) := hRC.log hRpos.ne'
  have lhC : ContDiffAt ℝ 2 (fun u => Real.log (A.h u)) (basePart₂ z) := hhC.log hhpos.ne'
  have eS : (fun u => Real.log (Sf d G A m F u)) =ᶠ[𝓝 (basePart₂ z)]
      fun u => (Real.log (Qf d G u + Ef A m F u) - Real.log (Rf d u)) -
        ((2 * m : ℕ) : ℝ) * Real.log (A.h u) := by
    filter_upwards [isOpen_blockNZ.mem_nhds hxo] with u hu
    have h1 := QE_pos hgen he hG hGy hFspan hu
    have h2 := Rf_pos d hu
    have h3 := A.pos u hu
    rw [Sf, Real.log_div h1.ne' (mul_pos h2 (pow_pos h3 _)).ne', Real.log_mul h2.ne' (pow_pos h3 _).ne',
      Real.log_pow]
    ring
  have LS : leviForm (fun u => Real.log (Sf d G A m F u)) (basePart₂ z) (basePart₂ w) =
      leviForm (fun u => Real.log (Qf d G u + Ef A m F u)) (basePart₂ z) (basePart₂ w) -
        leviForm (fun u => Real.log (Rf d u)) (basePart₂ z) (basePart₂ w) -
        ((2 * m : ℕ) : ℝ) * leviForm (fun u => Real.log (A.h u)) (basePart₂ z) (basePart₂ w) := by
    rw [leviForm_congr eS, leviForm_sub (lQEC.sub lRC) (contDiffAt_const.mul lhC), leviForm_sub lQEC lRC,
      leviForm_const_mul lhC]

  have hHx : ev (chartMon c₀ (d c₀)) (basePart₂ z) ≠ 0 := by
    rw [ev, eval_chartMon]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc₀ k)
  obtain ⟨hUC, hU0, hUd1, hUd2, hUl⟩ := isFlat_Uf h₂ hsm he hG hGy hF c₀ hz hw
  have hsumC : ContDiffAt ℝ 2 (fun u => ∑ j, ‖ev (G c₀ j) u‖ ^ 2) (basePart₂ z) :=
    ContDiffAt.sum fun j _ => (contDiff_normSq_eval _).contDiffAt
  have hsumpos : 0 < ∑ j, ‖ev (G c₀ j) (basePart₂ z)‖ ^ 2 := sumSq_pos hgx
  have hP1C : ContDiffAt ℝ 2 (fun u => Rf d u * ∑ j, ‖ev (G c₀ j) u‖ ^ 2) (basePart₂ z) := hRC.mul hsumC
  have hP1pos : 0 < Rf d (basePart₂ z) * ∑ j, ‖ev (G c₀ j) (basePart₂ z)‖ ^ 2 := mul_pos hRpos hsumpos
  have hPUpos : Rf d (basePart₂ z) * ∑ j, ‖ev (G c₀ j) (basePart₂ z)‖ ^ 2 + Uf d G A m F c₀ (basePart₂ z) ≠ 0 := by
    rw [hU0, add_zero]
    exact hP1pos.ne'
  have lHC : ContDiffAt ℝ 2 (fun u => Real.log (‖ev (chartMon c₀ (d c₀)) u‖ ^ 2)) (basePart₂ z) :=
    (contDiff_normSq_eval _).contDiffAt.log (pow_ne_zero _ (norm_ne_zero_iff.mpr hHx))
  have hHopen : IsOpen {u : (Σ k, ι k) → ℂ | ev (chartMon c₀ (d c₀)) u ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have eQE : (fun u => Real.log (Qf d G u + Ef A m F u)) =ᶠ[𝓝 (basePart₂ z)]
      fun u => Real.log (Rf d u * ∑ j, ‖ev (G c₀ j) u‖ ^ 2 + Uf d G A m F c₀ u) -
        Real.log (‖ev (chartMon c₀ (d c₀)) u‖ ^ 2) := by
    filter_upwards [isOpen_blockNZ.mem_nhds hxo, hHopen.mem_nhds hHx] with u hu hHu
    have h1 := QE_pos hgen he hG hGy hFspan hu
    have h2 : (0 : ℝ) < ‖ev (chartMon c₀ (d c₀)) u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hHu) 2
    rw [← decomp, Real.log_mul h2.ne' h1.ne']
    ring
  have LQE : leviForm (fun u => Real.log (Qf d G u + Ef A m F u)) (basePart₂ z) (basePart₂ w) =
      leviForm (fun u => Real.log (Rf d u * ∑ j, ‖ev (G c₀ j) u‖ ^ 2)) (basePart₂ z) (basePart₂ w) := by
    rw [leviForm_congr eQE, leviForm_sub ((hP1C.add hUC).log hPUpos) lHC,
      levi_log_normSq h₃ h₄ (analyticAt_eval _ _) hHx, sub_zero]
    exact h₁ _ (fun u => Rf d u * ∑ j, ‖ev (G c₀ j) u‖ ^ 2) (Uf d G A m F c₀) (basePart₂ z) (basePart₂ w)
      hP1C hUC hP1pos hU0 hUd1 hUd2 hUl
  have hsumopen : IsOpen {u : (Σ k, ι k) → ℂ | (∑ j, ‖ev (G c₀ j) u‖ ^ 2) ≠ 0} :=
    isOpen_ne_fun (continuous_finsetSum _ fun j _ =>
      ((MvPolynomial.continuous_eval _).norm.pow 2)) continuous_const
  have lGC : ContDiffAt ℝ 2 (fun u => Real.log (∑ j, ‖ev (G c₀ j) u‖ ^ 2)) (basePart₂ z) :=
    hsumC.log hsumpos.ne'
  have eP1 : (fun u => Real.log (Rf d u * ∑ j, ‖ev (G c₀ j) u‖ ^ 2)) =ᶠ[𝓝 (basePart₂ z)]
      fun u => Real.log (Rf d u) + Real.log (∑ j, ‖ev (G c₀ j) u‖ ^ 2) := by
    filter_upwards [isOpen_blockNZ.mem_nhds hxo, hsumopen.mem_nhds hsumpos.ne'] with u hu hsu
    exact Real.log_mul (Rf_pos d hu).ne' hsu
  have LG : leviForm (fun u => Real.log (∑ j, ‖ev (G c₀ j) u‖ ^ 2)) (basePart₂ z) (basePart₂ w) =
      2 * leviForm (fun u : Fin N → ℂ => Real.log (∑ j, ‖u j‖ ^ 2) / 2) (fun j => ev (G c₀ j) (basePart₂ z))
        (fun j => fderiv ℂ (ev (G c₀ j)) (basePart₂ z) (basePart₂ w)) := by
    have hfsC : ContDiffAt ℝ 2 (fun x' => (fun u : Fin N → ℂ => Real.log (∑ j, ‖u j‖ ^ 2) / 2)
        ((fun x' (j : Fin N) => ev (G c₀ j) x') x')) (basePart₂ z) :=
      (contDiffAt_fs hgx).comp _ (hgan.contDiffAt.restrict_scalars ℝ)
    have e : (fun u => Real.log (∑ j, ‖ev (G c₀ j) u‖ ^ 2)) = fun x' => 2 *
        (fun u : Fin N → ℂ => Real.log (∑ j, ‖u j‖ ^ 2) / 2) ((fun x' (j : Fin N) => ev (G c₀ j) x') x') := by
      funext x'
      simp only
      ring
    rw [e, leviForm_const_mul hfsC, h₃ _ _ _ _ _ _ hgan (contDiffAt_fs hgx), hDg]
  have LP1 := leviForm_congr eP1 (basePart₂ w)
  rw [leviForm_add lRC lGC, LG] at LP1

  have hf1C : ContDiffAt ℝ 2 (fun z' : (Σ k, addIdx ι N k) → ℂ => Real.log (∑ j, ‖z' ⟨none, j⟩‖ ^ 2) / 2) z :=
    (contDiffAt_fs hnz).comp z ((newL ι N).restrictScalars ℝ).contDiff.contDiffAt
  have hf2C : ContDiffAt ℝ 2 (fun z' : (Σ k, addIdx ι N k) → ℂ => Real.log (Sf d G A m F (basePart₂ z')) / 2) z :=
    (hlogSC.div_const 2).comp z ((oldL ι N).restrictScalars ℝ).contDiff.contDiffAt
  rw [leviForm_sub hf1C hf2C, L1, L2, LS, LQE, LP1]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
