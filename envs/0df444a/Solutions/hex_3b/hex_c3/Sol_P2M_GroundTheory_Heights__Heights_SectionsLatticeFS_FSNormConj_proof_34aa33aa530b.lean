-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_FSNormConj_proof_34aa33aa530b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:39:17.835072+00:00
-- url     : https://prove2.me/submissions/b9297ce8-5912-4d6b-8687-d96fd8a0c716

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_65.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSNormConj
import Theorems.hex_0a.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fibreEquivComplex_value_eq_41ceb6ef1f9c
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_ad.hex_58.Thm_P2M_GroundTheory_Heights__Heights_CP_conjVec_apply_9c3c87898f6f
import Theorems.hex_63.hex_38.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalAtPoint_conjPoint_germ_45903b3049d5
import Theorems.hex_3f.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_exists_rep_conj_2c23e969a522
import Theorems.hex_9c.hex_22.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_point_conjPoint_26b8e7f40916
import Theorems.hex_07.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_euclideanNorm_smul_0b7abe7d8fda
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS
namespace FSNormConj
theorem _root_.solution (h : FSIndex.Statement.{u}) : FSNormConj.Statement.{u} := by
  intro A _ N n ρ U s x hx hx'
  obtain ⟨j, hj⟩ : ∃ j, x.1.rep j ≠ 0 := ⟨_, rep_chartIndex_ne_zero x.1⟩
  obtain ⟨c, hc⟩ := exists_rep_conj x.1
  have hcj : (CP.conj x.1).rep j = (c : ℂ) * starRingEnd ℂ (x.1.rep j) := by
    rw [hc, Pi.smul_apply, smul_eq_mul, CP.conjVec_apply]
  have hj' : ((self A N).conjPoint ρ x).1.rep j ≠ 0 := by
    change (CP.conj x.1).rep j ≠ 0
    rw [hcj]
    exact mul_ne_zero c.ne_zero ((map_ne_zero _).mpr hj)
  have hpj := point_mem_stdOpen x hj
  obtain ⟨r, hr⟩ := (bijective_smul_germ hpj (isBasisOn_frame (A := A) j n)).2 (germM hx s)
  obtain ⟨V, -, hpV, f, rfl⟩ :=
    TopCat.Presheaf.exists_le_germ_eq (X := (self A N).X.toTopCat) (self A N).X.sheaf.obj r hx
  have key : ∀ (q : (self A N).X) (_ : q = (self A N).point x) (φ : locRing (self A N).X q →+* ℂ)
      (hqU : q ∈ U) (hqj : q ∈ ProjSpace.stdOpen A N j) (hqV : q ∈ V),
      fibreEquivComplex φ hqj (isBasisOn_frame (A := A) j n) (value φ hqU s) = φ (germR hqV f) := by
    intro q hq φ hqU hqj hqV
    subst hq
    exact fibreEquivComplex_value_eq φ hqU hqj _ s _ hr.symm
  have hV' : (self A N).point ((self A N).conjPoint ρ x) ∈ V := by
    rw [point_conjPoint]
    exact hpV
  have hj'' := point_mem_stdOpen _ hj'
  rw [h A N n _ _ j hj', h A N n ρ x j hj]
  unfold sectionValue
  rw [key _ (point_conjPoint _ x) _ hx' hj'' hV', key _ rfl _ hx hpj hpV,
    evalAtPoint_conjPoint_germ _ x hpV hV', Complex.norm_conj]
  have hn : norm2 (CP.conj x.1).rep = ‖(c : ℂ)‖ * norm2 x.1.rep := by
    rw [hc, euclideanNorm_smul]
    congr 1
    simp [norm2, normSq2, CP.conjVec_apply]
  have hc0 : 0 < ‖(c : ℂ)‖ := norm_pos_iff.mpr c.ne_zero
  change _ * ‖(CP.conj x.1).rep j‖ ^ n / norm2 (CP.conj x.1).rep ^ n = _
  rw [hn, hcj, norm_mul, Complex.norm_conj, mul_pow, mul_pow]
  field_simp
end FSNormConj
end GroundTheory.Heights₂.Heights.SectionsLatticeFS
