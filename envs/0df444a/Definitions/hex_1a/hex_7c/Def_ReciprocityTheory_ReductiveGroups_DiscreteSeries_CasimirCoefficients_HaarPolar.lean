-- Prove2me | Definitions.hex_1a.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_HaarPolar
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_HaarPolar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:05.997928+00:00
-- url     : https://prove2.me/theorems/1a7cbe8c-544d-5250-929b-012a385b215e
-- title:
--   Haar Polar
-- statement:
--   Definitions and structural lemmas for Haar Polar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/HaarPolar.lean

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_5d.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBound
import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_61.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_S7_left_inv_of_inUJ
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
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
namespace ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
abbrev Pt (ε : Fin n → Bool) := {a : Fin n // ε a = true}
abbrev Qt (ε : Fin n → Bool) := {a : Fin n // ε a = false}
def pOfB (ε : Fin n → Bool) (B : Pt ε → Qt ε → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b =>
    if ha : ε a = true then (if hb : ε b = false then B ⟨a, ha⟩ ⟨b, hb⟩ else 0)
    else (if hb : ε b = true then star (B ⟨b, hb⟩ ⟨a, by simpa using ha⟩) else 0)
open Classical in

def toUJ (ε : Fin n → Bool) (m : Matrix (Fin n) (Fin n) ℂ) : UJ ε :=
  if h : inUJ ε m then
    ⟨⟨m, Jm ε * mᴴ * Jm ε, mul_eq_one_comm.mp (left_inv_of_inUJ ε m h), left_inv_of_inUJ ε m h⟩, h⟩
  else 1
def phiF (ε : Fin n → Bool) (B : Pt ε → Qt ε → ℂ) : PCoord ε → ℂ := fun ab => pOfB ε B ab.1.1 ab.1.2
theorem pOfB_star (ε : Fin n → Bool) (B : Pt ε → Qt ε → ℂ) (a b : Fin n) :
    star (pOfB ε B b a) = pOfB ε B a b := by
  cases ha : ε a <;> cases hb : ε b <;> simp [pOfB, ha, hb]
theorem pOfB_zero (ε : Fin n → Bool) (B : Pt ε → Qt ε → ℂ) {a b : Fin n} (h : ε a = ε b) :
    pOfB ε B a b = 0 := by
  cases ha : ε a <;> cases hb : ε b <;> simp_all [pOfB]
theorem pmat_phiF (ε : Fin n → Bool) (B : Pt ε → Qt ε → ℂ) : pmat (phiF ε B) = pOfB ε B := by
  funext a b
  simp only [pmat]
  split_ifs with h1 h2
  · rfl
  · exact pOfB_star ε B a b
  · refine (pOfB_zero ε B ?_).symm
    by_contra hne
    rcases lt_trichotomy a b with h | h | h
    · exact h2 ⟨h, Ne.symm hne⟩
    · exact hne (h ▸ rfl)
    · exact h1 ⟨h, hne⟩
def phiL (ε : Fin n → Bool) : (Pt ε → Qt ε → ℂ) ≃ₗ[ℝ] (PCoord ε → ℂ) where
  toFun := phiF ε
  invFun z := fun a b => pmat z a.1 b.1
  map_add' B B' := by
    funext ab
    simp only [phiF, pOfB, Matrix.of_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' r B := by
    funext ab
    simp only [phiF, pOfB, Matrix.of_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp
  left_inv B := by
    funext a b
    show pmat (phiF ε B) a.1 b.1 = B a b
    rw [pmat_phiF]
    simp [pOfB, a.2, b.2]
  right_inv z := by
    funext ab
    obtain ⟨⟨a, b⟩, hlt, hne⟩ := ab
    dsimp only at hlt hne
    simp only [phiF, pOfB, Matrix.of_apply]
    by_cases ha : ε a = true
    · have hb : ε b = false := by cases hb : ε b <;> simp_all
      simp only [dif_pos ha, dif_pos hb, pmat, dif_pos (And.intro hlt hne)]
    · have hb : ε b = true := by cases hb : ε b <;> simp_all
      have h1 : ¬ (a < b ∧ ε b ≠ ε a) := fun h => lt_asymm h.1 hlt
      have h2 : b < a ∧ ε a ≠ ε b := ⟨hlt, hne⟩
      simp only [dif_neg ha, dif_pos hb, pmat, dif_neg h1, dif_pos h2, star_star]
end ReciprocityTheory.ChartRestriction.DS.S7


