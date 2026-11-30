-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.norm_of_torsVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:39:24.583414+00:00
-- url     : https://prove2.me/submissions/7ddb52ec-7dcd-4d62-8ca0-4b9ef5d0acd2

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Theorems.hex_03.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_eq_of_norm_periodic
import Theorems.hex_d9.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_top_le_iff_pt
import Theorems.hex_70.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valF_unit_ne
import Theorems.hex_4b.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_pt_add_lat
import Theorems.hex_7a.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_pt_zero
import Theorems.hex_c8.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_mem_lat_of_tors
import Theorems.hex_e7.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_fi_ne
import Theorems.hex_35.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_norm_fi
import Theorems.hex_35.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_dualNumber_unit_mul_decomposition
import Theorems.hex_06.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_mem_wc
import Theorems.hex_35.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_Wf_eq
import Theorems.hex_9a.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_Wf_diff
import Theorems.hex_03.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_herm_nsmul_re
import Theorems.hex_8e.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_Wf_per
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ}
  (a : ArchFrame P z g)
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
theorem _root_.solution {n : ℕ} (s : Out.H0 P.L n) (θ : (Fin g → ℂ) → ℂ) (y : Over.mk z ⟶ G) (w : Fin g → ℂ)
    (N : ℕ) (T : ℂ) (hθ : a.IsFn s θ) (hy : y.left = a.pt w) (hT : TorsVal P s y N T) :
    ‖T‖ = a.nrm n θ w ^ (N ^ 2) := by
  obtain ⟨-, hN, t, i₀, i, ht, h0, hi, hE⟩ := hT
  rw [← pt_zero a] at hE h0
  rw [hy] at hE hi
  have h0' : a.pt 0 c0 ∈ P.L.U i₀ := (top_le_iff_pt _ _).1 h0
  have hi' : a.pt w c0 ∈ P.L.U i := (top_le_iff_pt _ _).1 hi
  have hl := mem_lat_of_tors a y w N hy hN
  have hptl : a.pt (N • w) = a.pt 0 := by
    have e := pt_add_lat a 0 hl
    rwa [zero_add] at e
  have hN0 : a.pt (N • (0 : Fin g → ℂ)) c0 ∈ P.L.U i₀ := by rw [smul_zero]; exact h0'
  have hNw : a.pt (N • w) c0 ∈ P.L.U i₀ := by rw [hptl]; exact h0'
  have hW : Wf a t w = Wf a t 0 :=
    eq_of_norm_periodic a.u.Λ a.u.full (Wf_diff a t ht) (fun l hl v => Wf_per a t ht hl v) w 0
  rw [Wf_eq a t ht hNw hi', Wf_eq a t ht hN0 h0'] at hW
  simp only [R] at hW
  rw [smul_zero] at hW
  have hrig := a.rig i₀ h0
  rw [← hrig] at hE
  rw [hθ i w hi] at hE
  have key := dualNumber_unit_mul_decomposition (fi_ne a h0') (fi_ne a hi') (fi_ne a hNw)
    (valF_unit_ne (a.pt 0) (t.s ![i₀, i₀]) (mem_wc a hN0 h0')) hE hW
  have hn := congrArg norm key
  simp only [norm_mul, norm_pow] at hn
  have hr := norm_fi a h0' ⟨N • w, hl⟩
  simp only [zero_add] at hr
  rw [herm_nsmul_re] at hr
  have h00 : (a.herm 0 (N • w)).re = 0 := by simp [ArchFrame.herm]
  rw [h00] at hr
  simp only [mul_zero, zero_add] at hr
  have hF : ‖fi a i₀ (N • w)‖ ≠ 0 := norm_ne_zero_iff.2 (fi_ne a hNw)
  rw [hr, mul_pow] at hn
  have hn' : ‖T‖ * Real.exp (Real.pi / 2 * ((N : ℝ) ^ 2 * (a.herm w w).re)) ^ n = ‖θ w‖ ^ (N ^ 2) :=
    mul_right_cancel₀ (pow_ne_zero n hF) (by rw [_root_.mul_assoc]; exact hn)
  rw [ArchFrame.nrm, mul_pow, ← hn', _root_.mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  have e0 : (n : ℝ) * (Real.pi / 2 * ((N : ℝ) ^ 2 * (a.herm w w).re)) +
      ((N ^ 2 : ℕ) : ℝ) * (-(Real.pi * n / 2) * (a.herm w w).re) = 0 := by
    push_cast
    ring
  rw [e0, Real.exp_zero, _root_.mul_one]
end GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
