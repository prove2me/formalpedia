-- Prove2me | Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:09:16.100216+00:00
-- url     : https://prove2.me/theorems/f9e5e285-fca9-5e58-8a4e-dfb5f6fc58a4
-- title:
--   Constant Term Auxiliary Statement B
-- statement:
--   Definitions and structural lemmas for Constant Term Auxiliary Statement B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermAuxiliaryStatementB.lean

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_22.hex_f0.Thm_GlobalTheory_CuspRep_val_mem_invSet
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext
import Theorems.hex_8d.hex_4d.Thm_P2M_GlobalTheory_SmGL_val_emb__6050fcaf31c9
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.CTFin.Slice2
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
theorem map_lev {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : GL (Fin r) R × GL (Fin s) R) :
    Matrix.GeneralLinearGroup.map f (lev R r s g) =
      lev S r s (Matrix.GeneralLinearGroup.map f g.1, Matrix.GeneralLinearGroup.map f g.2) := by
  apply Units.ext
  change (lev R r s g).val.map f = (lev S r s _).val
  rw [GlobalTheory.SmGL.val_emb₂, GlobalTheory.SmGL.val_emb₂]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
  rcases (GlobalTheory.SmGL.stdSum (rfl : r + s = r + s)).symm i with a | a <;>
    rcases (GlobalTheory.SmGL.stdSum (rfl : r + s = r + s)).symm j with b | b <;> simp <;> rfl
theorem lev_infGL (a : GL (Fin r) (Cinf E)) (b : GL (Fin s) (Cinf E)) :
    lev (Ad E) r s (infGL E r a, infGL E s b) = infGL E (r + s) (lev (Cinf E) r s (a, b)) := by
  refine ga_ext ?_ ?_
  · rw [map_lev, pInf_infGL, pInf_infGL, pInf_infGL]
  · rw [map_lev, pFin_infGL, pFin_infGL, pFin_infGL]
    exact map_one _
theorem lev_mul_right (R : Type) [CommRing R] (a : GL (Fin r) R) (b c : GL (Fin s) R) :
    lev R r s (a, b * c) = lev R r s (a, b) * lev R r s (1, c) := by
  rw [← map_mul, Prod.mk_mul_mk, mul_one]
theorem star_lev (k : Kinf E s) :
    star (lev (Cinf E) r s (1, Unitary.toUnits k)).val = (lev (Cinf E) r s (1, (Unitary.toUnits k)⁻¹)).val := by
  rw [GlobalTheory.SmGL.val_emb₂, GlobalTheory.SmGL.val_emb₂]
  have e : ((Unitary.toUnits k)⁻¹).val = star (Unitary.toUnits k).val := rfl
  ext i j
  simp only [Matrix.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (GlobalTheory.SmGL.stdSum (rfl : r + s = r + s)).symm i with a | a <;>
    rcases (GlobalTheory.SmGL.stdSum (rfl : r + s = r + s)).symm j with b | b <;> simp [e, Matrix.one_apply, eq_comm] <;> split_ifs <;> simp
variable (E r s) in

def levK : Kinf E s →* Kinf E (r + s) where
  toFun k := ⟨(lev (Cinf E) r s (1, Unitary.toUnits k)).val, by
    refine Matrix.mem_unitaryGroup_iff.2 ?_
    rw [star_lev, ← Units.val_mul, ← map_mul, Prod.mk_mul_mk]
    simp
    exact map_one (lev (Cinf E) r s)⟩
  map_one' := Subtype.ext (by simp; exact map_one (lev (Cinf E) r s))
  map_mul' k l := Subtype.ext (by
    change (lev (Cinf E) r s (1, Unitary.toUnits (k * l))).val = (lev (Cinf E) r s (1, Unitary.toUnits k)).val * (lev (Cinf E) r s (1, Unitary.toUnits l)).val
    rw [← Units.val_mul, ← map_mul, Prod.mk_mul_mk, map_mul, one_mul])
def lev2 (R : Type) [CommRing R] (r s : ℕ) : GL (Fin s) R →* GL (Fin (r + s)) R :=
  (lev R r s).comp (MonoidHom.inr _ _)
theorem lev_infGL_one (y : GL (Fin s) (Cinf E)) :
    lev (Ad E) r s (1, infGL E s y) = infGL E (r + s) (lev (Cinf E) r s (1, y)) := by
  rw [← lev_infGL, map_one]
def blkL (x : Lie E s) : Lie E (r + s) :=
  toL (Matrix.reindex (GlobalTheory.SmGL.stdSum (rfl : r + s = r + s)) (GlobalTheory.SmGL.stdSum (rfl : r + s = r + s))
    (Matrix.fromBlocks 1 0 0 (Matrix.of x)))
theorem contDiff_blkL : ContDiff ℝ ∞ (blkL (E := E) (r := r) (s := s)) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  simp only [blkL, Matrix.reindex_apply, Matrix.submatrix_apply]
  change ContDiff ℝ ∞ fun x : Lie E s => Matrix.fromBlocks 1 0 0 (Matrix.of x)
    ((GlobalTheory.SmGL.stdSum (rfl : r + s = r + s)).symm i) ((GlobalTheory.SmGL.stdSum (rfl : r + s = r + s)).symm j)
  rcases (GlobalTheory.SmGL.stdSum (rfl : r + s = r + s)).symm i with a | a <;>
    rcases (GlobalTheory.SmGL.stdSum (rfl : r + s = r + s)).symm j with b | b
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact (contDiff_apply ℝ _ b).comp (contDiff_apply ℝ _ a)
theorem blkL_val (y : GL (Fin s) (Cinf E)) : blkL (r := r) (toL y.val) = toL (lev (Cinf E) r s (1, y)).val := by
  simp only [blkL]
  rw [GlobalTheory.SmGL.val_emb₂]
  rfl
theorem res_mem_Sm (F : Sm E (r + s)) : (fun m : GA E s => F.1 (lev (Ad E) r s (1, m))) ∈ Sm E s := by
  intro g
  refine ((F.2 (lev (Ad E) r s (1, g))).comp contDiff_blkL.contDiffOn ?_).congr ?_
  · intro x hx
    obtain ⟨u, hu⟩ := id hx
    have e : x = toL u.val := hu.symm
    subst e
    rw [blkL_val]
    exact val_mem_invSet _
  · intro x hx
    obtain ⟨u, hu⟩ := id hx
    have e : x = toL u.val := hu.symm
    subst e
    rw [chart_val, Function.comp_apply, blkL_val, chart_val, lev_mul_right, ← lev_infGL_one]
def bnd {a : ℕ} (c : GL (Fin a) (Cinf E)) : ℝ := 1 + ‖rmul (toL c.val)‖ + ‖lmul (toL (c⁻¹).val)‖
def hh (m₁ : GA E r) (t : GL (Fin (r + s)) (Af E)) (κ : Kinf E (r + s)) : GA E (r + s) :=
  lev (Ad E) r s (m₁, 1) * finGL E (r + s) t * infGL E (r + s) (Unitary.toUnits κ)
def sl (F : Sm E (r + s)) (m₁ : GA E r) (t : GL (Fin (r + s)) (Af E)) (κ : Kinf E (r + s)) : Sm E s :=
  ⟨fun m => (rt E (r + s) (hh m₁ t κ) F).1 (lev (Ad E) r s (1, m)), res_mem_Sm _⟩
variable (r) in

def L₂ (L : Subgroup (GL (Fin (r + s)) (Af E))) (t : GL (Fin (r + s)) (Af E)) : Subgroup (GL (Fin s) (Af E)) :=
  L.comap ((MulAut.conj t⁻¹).toMonoidHom.comp (lev2 (Af E) r s))
end GlobalTheory.CompanionTheory.CTFin.Slice2
end


