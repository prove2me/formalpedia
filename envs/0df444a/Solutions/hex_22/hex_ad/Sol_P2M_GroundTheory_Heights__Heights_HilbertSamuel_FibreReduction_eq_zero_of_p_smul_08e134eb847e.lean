-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_eq_zero_of_p_smul_08e134eb847e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:23:18.790667+00:00
-- url     : https://prove2.me/submissions/6ef6ed38-8294-4cdd-83ac-d602e121119e

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_2f.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_smul_mk_f8b5b4651af7
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (p : ℕ)
variable {y p}
variable (y)
variable (p)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
theorem _root_.solution (hP : (mCoordIdeal y).IsPrime) (hH : IsHorizontal (mCoordIdeal y)) (hp : p ≠ 0)
    (I : ∀ k, Finset (ι k)) (x : LocalizedModule (KH.cellMon ℤ I) (MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ))
    (h : (p : ℤ) • x = 0) : x = 0 := by
  have hpP : ((p : ℤ) : MRingOver ℤ ι) ∉ mCoordIdeal y := by
    intro hmem
    have h1 : (p : ℤ) ∈ (mCoordIdeal y).comap (C : ℤ →+* MRingOver ℤ ι) := by
      rw [Ideal.mem_comap, eq_intCast]
      exact hmem
    rw [hH, Ideal.mem_bot] at h1
    exact hp (by exact_mod_cast h1)
  induction x using LocalizedModule.induction_on with
  | h m t =>
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective m
    rw [← Int.cast_smul_eq_zsmul (MRingOver ℤ ι), LocalizedModule.smul'_mk, GenOnFibres.smul_mk] at h
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp (h.trans (LocalizedModule.zero_mk 1).symm)
    simp only [one_smul, smul_zero, Submonoid.smul_def, GenOnFibres.smul_mk] at hu
    rw [Ideal.Quotient.eq_zero_iff_mem, idealOver_int] at hu
    have hu' : (u : MRingOver ℤ ι) * F ∈ mCoordIdeal y := by
      refine (hP.mem_or_mem ?_).resolve_left hpP
      convert hu using 1
      ring
    refine (LocalizedModule.mk_eq.mpr ⟨u, ?_⟩).trans (LocalizedModule.zero_mk 1)
    simp only [one_smul, smul_zero, Submonoid.smul_def, GenOnFibres.smul_mk]
    rw [Ideal.Quotient.eq_zero_iff_mem, idealOver_int]
    exact hu'
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
