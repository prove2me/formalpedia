-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.realizes_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:36.392367+00:00
-- url     : https://prove2.me/submissions/6e288f2d-ff5e-43a1-82dc-0fab4fb662ce

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Theorems.hex_b7.hex_fa.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_epsPairing_smul
import Theorems.hex_dc.hex_da.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_muLie_mk
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_88.hex_28.Thm_GlobalTheory_PDivGroup_pairing_flip_bijective
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply



set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
open GlobalTheory.PDivGroup GlobalTheory.Sandwich
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
variable [IsDomain O] {ε : PreTilt O p} (hε : IsPrimitiveSystem ε)
namespace GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
theorem _root_.solution (C : Type) [Field C] [Algebra O C] [IsIntegrallyClosedIn O C] [IsAlgClosed C]
    [CharZero C] : Realizes hε 1 1 (PDivGroup.mu p O) (padicAction _) (mult ε) (muBasis hε)
      (LinearEquiv.ofSubsingleton _ _) (muLie ε) where
  tate_act a t := by
    have h : (padicAction (PDivGroup.mu p O)).onTate O a t = a • t := by
      change tateMap _ _ O (algebraMap ℤ_[p] (CategoryTheory.End (PDivGroup.mu p O)) a) t = _
      rw [Algebra.algebraMap_eq_smul_one]
      exact (LinearMap.congr_fun (map_smul (tateMap _ _ O) a (CategoryTheory.CategoryStruct.id _)) t)
    rw [h, map_smul]
    simp [mult, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  fil_act a w := by
    rw [Subsingleton.elim (LinearEquiv.ofSubsingleton _ _ _ : (mult ε).Fil) 0,
      Subsingleton.elim (LinearEquiv.ofSubsingleton _ _ _ : (mult ε).Fil) 0]
    simp
  lie_act a m := by
    have h : ∀ x, (padicAction (PDivGroup.mu p O)).onLie a x = padicToO p O a • x := fun x => by
      change lieMap _ _ (algebraMap ℤ_[p] (CategoryTheory.End (PDivGroup.mu p O)) a) x = _
      rw [Algebra.algebraMap_eq_smul_one]
      exact (LinearMap.congr_fun (lieMap_smul (padicToO p O) a
        (CategoryTheory.CategoryStruct.id _)) x).trans (by simp)
    rw [h, ← map_smul, ← map_smul]
    congr 2
    ext i
    simp [actH, mult, Matrix.mulVec, dotProduct, Subsingleton.elim i 0, padicToO,
      Matrix.algebraMap_matrix_apply]
  al_eq t := by
    have h : fontaineTheta O p (Sandwich.mu ε) = 0 := by
      rw [Sandwich.mu, map_sub, fontaineTheta_teichmuller, map_one, sub_eq_zero]
      exact hε.zeta_zero
    rw [Subsingleton.elim (LinearEquiv.ofSubsingleton _ _ _ : (mult ε).Fil) 0]
    ext i
    simp [Datum.al, mult, Matrix.mulVec, dotProduct, h]
  b_eq x χ := by
    obtain ⟨q, rfl⟩ := (muLie ε).surjective x
    obtain ⟨m, rfl⟩ := (mult ε).Fil.mkQ_surjective q
    have he : (muBasis hε).symm (Pi.single 0 1) = epsTate hε := by
      simp only [muBasis, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
      exact one_smul ℤ_[p] (epsTate hε)
    set a := epsPairing hε (PDivGroup.mu p O) (epsTate hε) χ with ha
    have hχ : χ = a • constGen p O := by
      refine ((PDivGroup.mu p O).pairing_flip_bijective C).1 (LinearMap.ext fun t => ?_)
      obtain ⟨c, rfl⟩ := (epsEquiv hε).surjective t
      change pairing _ O (c • epsTate hε) χ = pairing _ O (c • epsTate hε) (a • constGen p O)
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← epsPairing_smul hε,
        pairing_apply _ (constGen p O), charHom_constGen, tateMap_id]
    rw [LinearEquiv.symm_apply_apply, ← dlog_eq_omegaMap]
    conv_rhs => rw [hχ, dlog_smul (padicToO p O), dlog_constGen, map_smul, muLie_mk]
    have hb : bQuot (mult ε) ((mult ε).Fil.mkQ m) = m := mult_bb m
    rw [hb, pairingO, Fin.sum_univ_one, he, ← ha]
    simp [mul_comm]
end GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
