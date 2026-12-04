-- Prove2me | solution 1 for Formalism.L2.DIV.CyclotomicLifting.spMat_selfAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:06:03.727841+00:00
-- url     : https://prove2.me/submissions/2144646f-88dc-479a-b37c-48197c49a2f0

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_6e.hex_cd.Thm_Formalism_L2_DIV_CyclotomicLifting_spMat_idem
import Theorems.hex_8f.hex_6c.Thm_Formalism_L2_DIV_CyclotomicLifting_spMat_comm_of
import Theorems.hex_4e.hex_37.Thm_Formalism_L2_DIV_CyclotomicLifting_spMat_opMat
import Theorems.hex_c0.hex_28.Thm_Formalism_L2_DIV_CyclotomicLifting_opMat_adj
import Theorems.hex_82.hex_4d.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_herm_of_pos
import Theorems.hex_60.hex_43.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_isUnit_of_pos
import Theorems.hex_4a.hex_58.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_normal_idem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open CyclotomicLifting
open Formalism.L2.DIV.CyclotomicLifting
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
variable (hc : Col.PairComm B.op) (hs : Col.SplitOver B.op)
namespace Formalism.L2.DIV.CyclotomicLifting
theorem _root_.solution (hv0 : IsConjAt v0) (hpos : (B.S.H.map v0.embedding).PosDef) (hH : B.OkH) :
    (spMat hc hs)ᴴ * B.S.H = B.S.H * spMat hc hs := by
  have hHh : B.S.Hᴴ = B.S.H := FinitelyNonzeroLinear.herm_of_pos hv0 hpos
  have hU : IsUnit B.S.H := FinitelyNonzeroLinear.isUnit_of_pos hpos
  have hdet : IsUnit B.S.H.det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  set H := B.S.H with hHdef
  set Pm := spMat hc hs with hPm
  let Pst : Matrix (Fin B.S.dim) (Fin B.S.dim) K := H⁻¹ * (Pmᴴ * H)
  have ha : Pmᴴ * H = H * Pst := by
    show Pmᴴ * H = H * (H⁻¹ * (Pmᴴ * H))
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hb : ∀ i, Pst * B.opMat i = B.opMat i * Pst := by
    intro i
    obtain ⟨i', hi'⟩ := opMat_adj hH i
    have h2 : H * B.opMat i = (B.opMat i')ᴴ * H := by
      have := congrArg Matrix.conjTranspose hi'
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hHh] at this
      exact this
    apply hU.mul_left_cancel
    calc H * (Pst * B.opMat i) = (H * Pst) * B.opMat i := (Matrix.mul_assoc _ _ _).symm
      _ = Pmᴴ * (H * B.opMat i) := by rw [← ha, Matrix.mul_assoc]
      _ = (Pmᴴ * (B.opMat i')ᴴ) * H := by rw [h2, Matrix.mul_assoc]
      _ = (B.opMat i' * Pm)ᴴ * H := by rw [Matrix.conjTranspose_mul]
      _ = (Pm * B.opMat i')ᴴ * H := by rw [spMat_opMat hc hs i']
      _ = (B.opMat i')ᴴ * (Pmᴴ * H) := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ((B.opMat i')ᴴ * H) * Pst := by rw [ha, Matrix.mul_assoc]
      _ = H * (B.opMat i * Pst) := by rw [← h2, Matrix.mul_assoc]
  have hcm : Pm * Pst = Pst * Pm := by
    let g : Module.End K B.S.Forms := Matrix.toLin B.S.basis B.S.basis Pst
    have hg : ∀ i, Commute (B.op i) g := by
      intro i
      have e : B.op i = Matrix.toLin B.S.basis B.S.basis (B.opMat i) :=
        (Matrix.toLin_toMatrix B.S.basis B.S.basis (B.op i)).symm
      show B.op i * g = g * B.op i
      rw [e, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin_mul, ← Matrix.toLin_mul, hb i]
    have := spMat_comm_of hc hs hg
    rwa [LinearMap.toMatrix_toLin] at this
  have hconj : ∀ A : Matrix (Fin B.S.dim) (Fin B.S.dim) K,
      (A.map v0.embedding)ᴴ = (Aᴴ).map v0.embedding := by
    intro A
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply]
    exact (hv0 (A j i)).symm
  have hE : Pst.map v0.embedding = Pm.map v0.embedding := by
    refine FinitelyNonzeroLinear.normal_idem hpos (Pm.map v0.embedding) (Pst.map v0.embedding) ?_ ?_ ?_
    · rw [← Matrix.map_mul, spMat_idem]
    · rw [hconj, ← Matrix.map_mul, ← Matrix.map_mul, ha]
    · rw [← Matrix.map_mul, ← Matrix.map_mul, hcm]
  have hE' : Pst = Pm := Matrix.map_injective v0.embedding.injective hE
  rw [ha, hE']
end Formalism.L2.DIV.CyclotomicLifting
