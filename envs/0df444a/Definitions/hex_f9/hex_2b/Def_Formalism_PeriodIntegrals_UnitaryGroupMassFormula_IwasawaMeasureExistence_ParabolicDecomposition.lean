-- Prove2me | Definitions.hex_f9.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ParabolicDecomposition
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ParabolicDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T12:39:41.017007+00:00
-- url     : https://prove2.me/theorems/f92baf52-1a03-57a1-89d6-ca4e31593559
-- title:
--   Parabolic Decomposition
-- statement:
--   Definitions and structural lemmas for Parabolic Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/ParabolicDecomposition.lean

import Definitions.hex_c8.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AntiLevWittJ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f4.hex_69.Thm_PI_IwaMeasEx_PD_unwc_mul
import Theorems.hex_1c.hex_a5.Thm_PI_IwaMeasEx_PD_unwc_one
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
namespace PI.IwaMeasEx.PD
open Matrix NumberField Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs Formalism.L2.S.S7.WittLeviSubgroups
open scoped TensorProduct
section Maps
variable {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) {ι : Type} [Fintype ι] [DecidableEq ι]
  (lev : ι → ℕ) {T : Matrix ι ι R}
end Maps
section Pt
variable {I : AutInst}
theorem sigR_inclE (x : I.E) :
    Formalism.UG.sigR I.cm.sig (Af I.F) (Formalism.UG.inclE (F := I.F) (Af I.F) x) =
      Formalism.UG.inclE (F := I.F) (Af I.F) (star x) := by
  show (Algebra.TensorProduct.map I.cm.sig (AlgHom.id I.F (Af I.F))) (x ⊗ₜ[I.F] (1 : Af I.F)) = star x ⊗ₜ[I.F] (1 : Af I.F)
  rw [Algebra.TensorProduct.map_tmul]
  rfl
theorem cT_map (M : Matrix (Fin I.n) (Fin I.n) I.E) :
    Formalism.UG.cT (Formalism.UG.sigR I.cm.sig (Af I.F)) (M.map (Formalism.UG.inclE (F := I.F) (Af I.F))) =
      Mᴴ.map (Formalism.UG.inclE (F := I.F) (Af I.F)) := by
  ext i j
  simp only [Formalism.UG.cT, transpose_apply, map_apply, conjTranspose_apply]
  exact sigR_inclE (M j i)
def ptF (h : GL (Fin I.n) I.E) (hh : (h : Matrix (Fin I.n) (Fin I.n) I.E)ᴴ * I.J * h = I.J) : I.Gf :=
  ⟨Units.map (RingHom.mapMatrix (Formalism.UG.inclE (F := I.F) (Af I.F))).toMonoidHom h, by
    show Formalism.UG.cT (Formalism.UG.sigR I.cm.sig (Af I.F)) ((h : Matrix (Fin I.n) (Fin I.n) I.E).map
        (Formalism.UG.inclE (F := I.F) (Af I.F))) * I.J.map (Formalism.UG.inclE (F := I.F) (Af I.F)) *
        (h : Matrix (Fin I.n) (Fin I.n) I.E).map (Formalism.UG.inclE (F := I.F) (Af I.F)) =
        I.J.map (Formalism.UG.inclE (F := I.F) (Af I.F))
    rw [cT_map, ← Matrix.map_mul, ← Matrix.map_mul, hh]⟩
theorem semiconj_phi (v : InfinitePlace I.F) : Function.Semiconj (I.φ v) star star := fun a => by
  rw [I.cm.cmUnram.2.1 (I.φ v) a]
  rfl
def ptV (h : GL (Fin I.n) I.E) (hh : (h : Matrix (Fin I.n) (Fin I.n) I.E)ᴴ * I.J * h = I.J)
    (v : InfinitePlace I.F) : Formalism.REAL.UJ (I.ε v) :=
  ⟨⟨(I.P v)⁻¹ * (h : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v,
    (I.P v)⁻¹ * ((h⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v, by
      calc (I.P v)⁻¹ * (h : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v *
            ((I.P v)⁻¹ * ((h⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v)
          = (I.P v)⁻¹ * (h : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * (I.P v * (I.P v)⁻¹) *
            ((h⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [rrg_P_mul_inv, Matrix.mul_one, Matrix.mul_assoc (I.P v)⁻¹, ← Matrix.map_mul, ← Units.val_mul,
              mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, rrg_P_inv_mul], by
      calc (I.P v)⁻¹ * ((h⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v *
            ((I.P v)⁻¹ * (h : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v)
          = (I.P v)⁻¹ * ((h⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * (I.P v * (I.P v)⁻¹) *
            (h : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [rrg_P_mul_inv, Matrix.mul_one, Matrix.mul_assoc (I.P v)⁻¹, ← Matrix.map_mul, ← Units.val_mul,
              inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, rrg_P_inv_mul]⟩, by
    show ((I.P v)⁻¹ * (h : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v)ᴴ * Formalism.REAL.Jm (I.ε v) *
      ((I.P v)⁻¹ * (h : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v) = Formalism.REAL.Jm (I.ε v)
    have hJm : Formalism.REAL.Jm (I.ε v) = (I.P v)ᴴ * I.J.map (I.φ v) * I.P v := (I.P_spec v).symm
    have hc : ((h : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v))ᴴ =
        ((h : Matrix (Fin I.n) (Fin I.n) I.E)ᴴ).map (I.φ v) := (conjTranspose_map _ (semiconj_phi v)).symm
    have e1 : ((I.P v)⁻¹)ᴴ * (I.P v)ᴴ = 1 := by
      rw [← conjTranspose_mul, rrg_P_mul_inv, conjTranspose_one]
    calc ((I.P v)⁻¹ * (h : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v)ᴴ * Formalism.REAL.Jm (I.ε v) *
          ((I.P v)⁻¹ * (h : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v)
        = (I.P v)ᴴ * ((h : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v))ᴴ * (((I.P v)⁻¹)ᴴ * (I.P v)ᴴ) *
            I.J.map (I.φ v) * (I.P v * (I.P v)⁻¹) * (h : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v := by
          rw [hJm]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (I.P v)ᴴ * (((h : Matrix (Fin I.n) (Fin I.n) I.E)ᴴ * I.J * h).map (I.φ v)) * I.P v := by
          rw [e1, rrg_P_mul_inv, hc]; simp only [Matrix.map_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Formalism.REAL.Jm (I.ε v) := by rw [hh, hJm]⟩
def ptOf (h : GL (Fin I.n) I.E) (hh : (h : Matrix (Fin I.n) (Fin I.n) I.E)ᴴ * I.J * h = I.J) : I.GA :=
  (fun v => ptV h hh v, ptF h hh)
end Pt
section Dec
variable {I : AutInst} {J : ℕ} (Fr : WittFrame I J) (c : Composition J)
def glOf (A Ai : Matrix (WIdx J (nz I J)) (WIdx J (nz I J)) I.E) (h1 : A * Ai = 1) (h2 : Ai * A = 1) :
    GL (Fin I.n) I.E :=
  ⟨unwc Fr A, unwc Fr Ai, by rw [unwc_mul, h1, unwc_one], by rw [unwc_mul, h2, unwc_one]⟩
end Dec
end PI.IwaMeasEx.PD
namespace PI.IwaMeasEx.Sk
open Formalism.L2.S.S7.DensDefs PI.IwaMeasEx.PD
end PI.IwaMeasEx.Sk
end


