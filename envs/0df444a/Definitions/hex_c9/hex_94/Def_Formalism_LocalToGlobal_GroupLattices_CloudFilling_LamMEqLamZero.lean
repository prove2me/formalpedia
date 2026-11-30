-- Prove2me | Definitions.hex_c9.hex_94.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_LamMEqLamZero
-- name    : Formalism_LocalToGlobal_GroupLattices_CloudFilling_LamMEqLamZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:42:42.790799+00:00
-- url     : https://prove2.me/theorems/c99496fd-01a5-5276-9df2-fb12c0245dc1
-- title:
--   Lam MEq Lam Zero
-- statement:
--   Definitions and structural lemmas for Lam MEq Lam Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/LamMEqLamZero.lean

import Definitions.hex_09.hex_62.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_LevelGatherings
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.UG Formalism.MainNotions.G Formalism.FrobeniusOrbits
open scoped TensorProduct
namespace Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem mono_from_one (w : ℕ → ℤ) (hm : ∀ j, 1 ≤ j → w j ≤ w (j + 1)) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : w i ≤ w j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (hm n (hi.trans hn))
theorem liftWt_antitone (t m : ℕ) (lam : Fin (m + 1) → ℤ) (hl : Antitone lam) (w : ℕ → ℤ)
    (h1 : -lam (Fin.last m) ≤ w 1) (hm : ∀ j, 1 ≤ j → w j ≤ w (j + 1)) (j : ℕ) : Antitone (liftWt t m lam w j) := by
  intro a b hab
  have hab' : a.val ≤ b.val := hab
  dsimp only [liftWt]
  by_cases hb : b.val < m + 1
  · have ha : a.val < m + 1 := lt_of_le_of_lt hab' hb
    rw [dif_pos ha, dif_pos hb]
    exact hl (Fin.mk_le_mk.mpr hab')
  · rw [dif_neg hb]
    by_cases ha : a.val < m + 1
    · rw [dif_pos ha]
      have h1 : w 1 ≤ w ((b.val - (m + 1)) / (t + 1) + 1) :=
        mono_from_one w hm le_rfl (Nat.le_add_left 1 _)
      have h2 : lam (Fin.last m) ≤ lam ⟨a.val, ha⟩ := hl (Fin.le_last _)
      linarith
    · rw [dif_neg ha]
      have hq : (a.val - (m + 1)) / (t + 1) ≤ (b.val - (m + 1)) / (t + 1) :=
        Nat.div_le_div_right (by omega)
      have h3 : w ((a.val - (m + 1)) / (t + 1) + 1) ≤ w ((b.val - (m + 1)) / (t + 1) + 1) :=
        mono_from_one w hm (Nat.le_add_left 1 _) (Nat.succ_le_succ hq)
      linarith
def fillsMk {p : ℕ} (G : GAtP p) (TT : ∀ v : Fin G.P.nV, Finset (Fin (G.P.n' v)))
    (a b : ∀ v : Fin G.P.nV, Fin (G.P.n' v) → ℤ) (c : ℕ) (base : ∀ v, IsBaseWeight (TT v) (a v) (b v) c (G.P.lam0 v))
    (t mm : ℕ) (w : ∀ v : Fin G.P.nV, ℕ → Fin (G.P.n' v) → ℤ)
    (w_ge : ∀ v s, max (c : ℤ) (-(G.P.lam0 v s (Fin.last G.P.m))) ≤ w v 1 s)
    (w_mono : ∀ v s j, 1 ≤ j → w v j s ≤ w v (j + 1) s) : Fills G where
  TT := TT
  a := a
  b := b
  c := c
  base := base
  t := t
  mm := mm
  w := w
  w_ge := w_ge
  w_mono := w_mono
  domJ := fun j v s => liftWt_antitone t G.P.m (G.P.lam0 v s) (G.P.dom v s) (fun i => w v i s)
    (le_trans (le_max_right _ _) (w_ge v s)) (fun i hi => w_mono v s i hi) j
theorem blkIdx_lt (R : Ranks) (j : ℕ) : R.k + (min j R.m - 1) * (R.t + 1) < R.N R.m := by
  simp only [Ranks.N]
  have h2 := R.two_le_m
  have h := Nat.mul_le_mul (show min j R.m - 1 + 1 ≤ R.m by omega) (le_refl (R.t + 1))
  rw [Nat.add_mul, Nat.one_mul] at h
  omega
def wRec (D : D7) (u : D.what₂.Word) (g : D.R.Psi) (j : ℕ) : ℤ :=
  -((D.fm u).lam D.R.m (D.eTau.symm g)).w ⟨D.R.k + (min j D.R.m - 1) * (D.R.t + 1), blkIdx_lt D.R j⟩
end Formalism.L2.G


