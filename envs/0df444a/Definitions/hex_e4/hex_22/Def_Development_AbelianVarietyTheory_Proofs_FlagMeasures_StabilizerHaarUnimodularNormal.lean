-- Prove2me | Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:25:24.201051+00:00
-- url     : https://prove2.me/theorems/e4221b31-eef9-4c78-8080-be5c0ff0d673
-- title:
--   Stabilizer Haar Unimodular Normal
-- statement:
--   Definitions and structural lemmas for Stabilizer Haar Unimodular Normal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8f.hex_22.Thm_GlobalTheory_Amp_Rad_Hb_apply
import Theorems.hex_06.hex_ac.Thm_GlobalTheory_Amp_Rad_herm_Hb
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.StabHaar
variable {r : ℕ}
def strIn (β : Fin r → ℕ) : (UTin β → ℂ) →ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ where
  toFun x := Matrix.of fun a b => if h : a < b ∧ β a = β b then x ⟨⟨(a, b), h.1⟩, h.2⟩ else 0
  map_add' x y := by ext a b; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  map_smul' c x := by ext a b; simp only [Matrix.smul_apply, Matrix.of_apply]; split_ifs <;> simp
variable {k : ℕ}
def gm (B B' : Matrix (Fin r) (Fin (k + 1)) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a b => herm (Hb k) (B' b) (B a)
theorem gm_eq (B B' : Matrix (Fin r) (Fin (k + 1)) ℂ) : gm B B' = Bᴴᵀ * Hb k * B'ᵀ := by
  ext a b
  simp only [gm, Matrix.of_apply, Rad.herm_Hb, Matrix.mul_apply, Rad.Hb_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [mul_assoc]
abbrev Amb (k r : ℕ) := Matrix (Fin r) (Fin (k + 1)) ℂ × Matrix (Fin r) (Fin r) ℂ
def topL (k r j : ℕ) : PTop k r j →ₗ[ℝ] Amb k r where
  toFun q := (Matrix.of fun a => if h : j ≤ a.val then q.1 ⟨a, h⟩ else 0,
    skewM (fun p => if h : j ≤ p.1.1.val then q.2.1 ⟨p, h⟩ else 0) (fun a => if h : j ≤ a.val then q.2.2 ⟨a, h⟩ else 0))
  map_add' x y := by
    ext a b
    · simp only [Prod.fst_add, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
    · simp only [Prod.snd_add, Matrix.add_apply, skewM]; split_ifs <;> simp <;> ring
  map_smul' c x := by
    ext a b
    · simp only [Prod.smul_fst, Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]; split_ifs <;> simp
    · simp only [Prod.smul_snd, Matrix.smul_apply, skewM, RingHom.id_apply]; split_ifs <;> simp <;> ring
variable {j : ℕ}
def TopC (j : ℕ) (y : Amb k r) : Prop :=
  (∀ a : Fin r, a.val < j → y.1 a = 0) ∧ y.2ᴴ = -y.2 ∧ ∀ a b : Fin r, a.val < j → y.2 a b = 0
instance : (volume : Measure (PTop k r j)).IsAddHaarMeasure :=
  haveI : (volume : Measure ({a : Fin r // j ≤ a.val} → Fin (k + 1) → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  haveI : (volume : Measure (({p : UT r // j ≤ p.1.1.val} → ℂ) × ({a : Fin r // j ≤ a.val} → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  Measure.prod.instIsAddHaarMeasure _ _
def hm (B : Matrix (Fin r) (Fin (k + 1)) ℂ) : Matrix (Fin r) (Fin (k + 1)) ℂ →ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ where
  toFun B' := (2⁻¹ : ℂ) • (gm B' B - gm B B')
  map_add' x y := by
    simp only [gm_eq, Matrix.conjTranspose_add, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, ← smul_add]
    congr 1; abel
  map_smul' c x := by
    simp only [gm_eq, Matrix.conjTranspose_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, star_trivial,
      RingHom.id_apply, ← smul_sub]
    exact smul_comm _ _ _
end GlobalTheory.Amp.StabHaar


