-- Prove2me | Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:40:59.058647+00:00
-- url     : https://prove2.me/theorems/f26182f3-aa47-554f-bd42-42bd23ba48bf
-- title:
--   Continuous Root Coords
-- statement:
--   Definitions and structural lemmas for Continuous Root Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupJacobian/ContinuousRootCoords.lean

import Definitions.hex_11.hex_fd.Def_Formalism_PeriodIntegrals_AmpRoot
import Definitions.hex_89.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_SUpPowEqZero
import Definitions.hex_55.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_BlkLt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ff.hex_8f.Thm_P2M_PI_AmpRootCommon_pt__invol_817c08619e32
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
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace PI.AmpRootJacW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
theorem mem_rootPat {p : Point ℂ (r + 1)} {i j : Fin (r + 1)} :
    (i, j) ∈ rootPat p ↔ i < j ∧ blockIdx p.1 i.val = blockIdx p.1 j.val := by
  simp only [rootPat, Finset.mem_filter, Finset.mem_univ, true_and]
theorem blockIdx_pv_eq : ∀ (bs : List (ℂ × ℕ)) (i : ℕ), i < (bs.map Prod.snd).sum →
    blockIdx bs (pv bs i) = blockIdx bs i
  | [], i, h => by simp at h
  | (t, s) :: bs, i, h => by
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hi : i < s
    · have h1 : s - 1 - i < s := by omega
      simp only [pv, blockIdx, hi, h1, ↓reduceIte]
    · have ih := blockIdx_pv_eq bs (i - s) (by omega)
      have h1 : ¬ (s + pv bs (i - s) < s) := by omega
      simp only [pv, blockIdx, hi, h1, ↓reduceIte, Nat.add_sub_cancel_left, ih]
theorem pv_lt_pv_of_lt_of_blockIdx_eq : ∀ (bs : List (ℂ × ℕ)) (i j : ℕ), i < j → blockIdx bs i = blockIdx bs j →
    j < (bs.map Prod.snd).sum → pv bs j < pv bs i
  | [], i, j, _, _, h => by simp at h
  | (t, s) :: bs, i, j, hij, hb, h => by
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hj : j < s
    · have hi : i < s := by omega
      simp only [pv, hi, hj, ↓reduceIte]
      omega
    · by_cases hi : i < s
      · simp only [blockIdx, hi, hj, ↓reduceIte] at hb
        omega
      · have hb' : blockIdx bs (i - s) = blockIdx bs (j - s) := by
          simp only [blockIdx, hi, hj, ↓reduceIte] at hb
          omega
        have ih := pv_lt_pv_of_lt_of_blockIdx_eq bs (i - s) (j - s) (by omega) hb' (by omega)
        simp only [pv, hi, hj, ↓reduceIte]
        omega
theorem tau_mem {p : Point ℂ (r + 1)} (q : rootPat p) : (ptσ p q.1.2, ptσ p q.1.1) ∈ rootPat p := by
  obtain ⟨hlt, hb⟩ := (mem_rootPat (i := q.1.1) (j := q.1.2)).mp q.2
  have hs : (p.1.map Prod.snd).sum = r + 1 := p.2.2
  have h1 := q.1.1.2
  have h2 := q.1.2.2
  rw [mem_rootPat]
  refine ⟨?_, ?_⟩
  · show pv p.1 q.1.2.val < pv p.1 q.1.1.val
    exact pv_lt_pv_of_lt_of_blockIdx_eq p.1 _ _ hlt hb (by omega)
  · show blockIdx p.1 (pv p.1 q.1.2.val) = blockIdx p.1 (pv p.1 q.1.1.val)
    rw [blockIdx_pv_eq p.1 _ (by omega), blockIdx_pv_eq p.1 _ (by omega)]
    exact hb.symm
def tauE (p : Point ℂ (r + 1)) : rootPat p ≃ rootPat p where
  toFun q := ⟨(ptσ p q.1.2, ptσ p q.1.1), tau_mem q⟩
  invFun q := ⟨(ptσ p q.1.2, ptσ p q.1.1), tau_mem q⟩
  left_inv q := by
    apply Subtype.ext
    simp only [ptσ_invol, Prod.mk.eta]
  right_inv q := by
    apply Subtype.ext
    simp only [ptσ_invol, Prod.mk.eta]
def cU (p : Point ℂ (r + 1)) (q : rootPat p) : ℂ := star (ptζ p q.1.2) / star (ptζ p q.1.1)
def phiR (p : Point ℂ (r + 1)) (v : rootPat p → ℂ) : rootPat p → ℂ :=
  fun q => cU p q * star (invC (rootPat p) v (tauE p q))
end PI.AmpRootJacW


