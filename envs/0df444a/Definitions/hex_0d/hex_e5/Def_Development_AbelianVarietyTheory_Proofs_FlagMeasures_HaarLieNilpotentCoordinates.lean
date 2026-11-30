-- Prove2me | Definitions.hex_0d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentCoordinates
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T04:02:24.468133+00:00
-- url     : https://prove2.me/theorems/0de5fbac-60d8-5897-a5dc-249effaccf9a
-- title:
--   Haar Lie Nilpotent Coordinates
-- statement:
--   Definitions and structural lemmas for Haar Lie Nilpotent Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarLieNilpotentCoordinates.lean

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgueStatement
import Theorems.hex_b3.hex_5d.Thm_Formalism_FourierDecayAlt_P_B2x3_wI_inj
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_3f.hex_ee.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_wI_inj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_34.hex_78.Thm_GlobalTheory_Amp_NHaar_skewM_add
import Theorems.hex_2c.hex_24.Thm_GlobalTheory_Amp_Rad_eI_inj
import Theorems.hex_81.hex_8f.Thm_GlobalTheory_Amp_Rad_eI_ne_wI
import Theorems.hex_3d.hex_d3.Thm_GlobalTheory_Amp_Rad_wI_inj
import Theorems.hex_c0.hex_d3.Thm_GlobalTheory_Amp_Rad_wI_ne_eI
import Theorems.hex_12.hex_47.Thm_GlobalTheory_Amp_UEmb_eI_inj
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.SnMass
open scoped ENNReal
namespace GlobalTheory.SnMass.NEntry
variable {k r : ℕ}
def NB (k : ℕ) (x : UT r → ℂ) : (Fin r → Fin (k + 1) → ℂ) →ₗ[ℝ] (Fin r → Fin (k + 1) → ℂ) where
  toFun C a j := ∑ c, (upper x - 1) a c * C c j
  map_add' C D := by ext a j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' t C := by ext a j; simp [Finset.mul_sum, mul_left_comm]
theorem skewM_smul (c : ℝ) (s : UT r → ℂ) (t : Fin r → ℝ) : skewM (c • s) (c • t) = c • skewM s t := by
  ext a b
  simp only [skewM, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp [mul_assoc]
def co (S : Matrix (Fin r) (Fin r) ℂ) : (UT r → ℂ) × (Fin r → ℝ) := (fun p => S p.1.1 p.1.2, fun a => (S a a).im)
theorem co_add (S S' : Matrix (Fin r) (Fin r) ℂ) : co (S + S') = co S + co S' := by
  ext <;> simp [co]
theorem co_smul (c : ℝ) (S : Matrix (Fin r) (Fin r) ℂ) : co (c • S) = c • co S := by
  ext <;> simp [co]
def NS (x : UT r → ℂ) : ((UT r → ℂ) × (Fin r → ℝ)) →ₗ[ℝ] ((UT r → ℂ) × (Fin r → ℝ)) where
  toFun v := co ((upper x - 1) * skewM v.1 v.2)
  map_add' v w := by rw [Prod.fst_add, Prod.snd_add, NHaar.skewM_add, Matrix.mul_add, co_add]
  map_smul' t v := by rw [Prod.smul_fst, Prod.smul_snd, skewM_smul, Matrix.mul_smul, co_smul]; rfl
def cj (B : Fin r → Fin (k + 1) → ℂ) : Fin r → Fin (k + 1) → ℂ := fun a j => -(star (B a j) * Rad.sg k j)
abbrev Idx (k r : ℕ) := {p : Fin (2 * r + k + 1) × Fin (2 * r + k + 1) // p.1.val < r ∧ p.1 < p.2 ∧ p.2.val ≤ r + k}
def idx (k r : ℕ) : UT r ⊕ Fin r × Fin (k + 1) ≃ Idx k r :=
  Equiv.ofBijective (Sum.elim
    (fun p => ⟨(eI k r p.1.1, eI k r p.1.2), p.1.1.2, p.2, by have := p.1.2.2; simp only [eI]; omega⟩)
    fun p => ⟨(eI k r p.1, wI k r p.2), p.1.2, by have := p.1.2; simp only [eI, wI, Fin.lt_def]; omega,
      by have := p.2.2; simp only [wI]; omega⟩) (by
    constructor
    · rintro (p | p) (q | q) h <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq, Rad.eI_inj, Rad.wI_inj, Rad.eI_ne_wI,
          Rad.wI_ne_eI, and_false] at h
      · exact congrArg _ (Subtype.ext (Prod.ext h.1 h.2))
      · exact congrArg _ (Prod.ext h.1 h.2)
    · rintro ⟨⟨i, j⟩, h1, h2, h3⟩
      by_cases h : j.val < r
      · exact ⟨.inl ⟨(⟨i.val, h1⟩, ⟨j.val, h⟩), h2⟩, rfl⟩
      · refine ⟨.inr (⟨i.val, h1⟩, ⟨j.val - r, by simp only at h3; omega⟩), Subtype.ext (Prod.ext rfl (Fin.ext ?_))⟩
        simp only [Sum.elim_inr, wI]; omega)
def glue (q : (UT r → ℂ) × (Fin r → Fin (k + 1) → ℂ)) : Idx k r → ℂ := fun p =>
  Sum.elim q.1 (fun y => q.2 y.1 y.2) ((idx k r).symm p)
def shift (x : UT r → ℂ) (B : Fin r → Fin (k + 1) → ℂ) : (UT r → ℂ) × (Fin r → ℝ) :=
  co (upper x * Matrix.of fun c b => -(herm (Hb k) (B b) (B c) / 2))
def tri (x : UT r → ℂ) (q : PPar k r) : PPar k r :=
  (cj q.1 + NB k x (cj q.1), shift x q.1 + (q.2 + NS x q.2))
end GlobalTheory.SnMass.NEntry


