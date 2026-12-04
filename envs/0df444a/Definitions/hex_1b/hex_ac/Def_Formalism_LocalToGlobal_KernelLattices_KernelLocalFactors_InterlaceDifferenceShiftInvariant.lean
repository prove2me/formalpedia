-- Prove2me | Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:14:22.470445+00:00
-- url     : https://prove2.me/theorems/1bac1050-54a6-56f6-bd07-c35e9d6f7e80
-- title:
--   Interlace Difference Shift Invariant
-- statement:
--   Definitions and structural lemmas for Interlace Difference Shift Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/InterlaceDifferenceShiftInvariant.lean

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Theorems.hex_b5.hex_9d.Thm_Formalism_BranchingDeterminantCap_bmLift_xi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_d9.hex_f5.Thm_Formalism_GradedWeylDivisibility_mem_dualWeyl_iff
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_6f.hex_9a.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Dom_anti
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
section Proj
variable {K : Type} [Field K] {σ : Type}
variable {ι : Type} [Fintype ι] {n : ℕ} (sg : ι → DomWeight n)
end Proj
section Adj
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ}
end Adj
section Transpose
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
  (lam : ι → DomWeight N) (sg : ι → DomWeight n)
end Transpose
section Period
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end Period
section Chi
variable {G : Type} [CommGroup G]
end Chi
end Formalism.L2.Ker
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
section Fock
variable {K : Type} [Field K] {σ : Type}
end Fock
section Proj
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
end Proj
section BCMaps
variable {K K' : Type} [Field K] [Field K'] (j : K →+* K')
variable {ι : Type} [Fintype ι]
end BCMaps
section Member
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
end Member
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
section Shift
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
end Shift
section Degen
open Classical
variable {K : Type} [Field K] {ι : Type} [Fintype ι]
def weylTwoBlockMatrix (τ0 : ι) (k : ℕ) : ι × Fin k × Fin k → ℕ := fun v => if v.1 = τ0 then 1 else 0
end Degen
section Degen2
open Classical
variable {K : Type} [Field K] {ι : Type} [Fintype ι]
end Degen2
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
section Coef
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
theorem lx_iC_ne_iL (i : Fin n) : iC hN i ≠ iL hN := by
  intro h
  have := congrArg Fin.val h
  simp [iC, iL] at this
  omega
theorem lx_eq_iC_of_ne (a : Fin N) (ha : a ≠ iL hN) : ∃ i : Fin n, iC hN i = a :=
  ⟨⟨a.1, by have := a.2; have : a.1 ≠ n := fun h => ha (Fin.ext h); omega⟩, Fin.ext rfl⟩
end Coef
section One
variable (K : Type) [Field K] {N n : ℕ} (hN : N = n + 1)
def lxRho (v : Fin (n + 1) × Fin n) : Fin N × Fin N := (Fin.cast hN.symm v.1, iC hN v.2)
theorem lxRho_inj : Function.Injective (lxRho hN) := by
  intro v w h
  simp only [lxRho, Prod.mk.injEq] at h
  exact Prod.ext (by simpa using h.1) (iC_inj hN h.2)
def lamN (lam : DomWeight N) : Fin n → ℕ := fun i => (lam.w (iC hN i) - lam.detShift).toNat
theorem lx_rename_minorA (i : Fin n) :
    rename (lxRho hN) (Formalism.GradedWeylDivisibility.initMinor K (Formalism.BranchingDeterminantCap.rowsA i) (by omega : i.val + 1 ≤ n)) =
      Formalism.GradedWeylDivisibility.lpMinor K (r := N) (n := N) (i.val + 1) (by have := i.2; omega) (by have := i.2; omega) := by
  unfold Formalism.GradedWeylDivisibility.initMinor Formalism.GradedWeylDivisibility.lpMinor
  rw [AlgHom.map_det]
  congr 1
  ext p q
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, rename_X]
  rfl
theorem lx_rename_minorB (i : Fin n) :
    rename (lxRho hN) (Formalism.GradedWeylDivisibility.initMinor K (Formalism.BranchingDeterminantCap.rowsB i) (by omega : i.val + 1 ≤ n)) = zMinor K hN i := by
  unfold Formalism.GradedWeylDivisibility.initMinor zMinor Formalism.GradedWeylDivisibility.initMinor
  rw [AlgHom.map_det]
  congr 1
  refine Matrix.ext fun p q => ?_
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, rename_X]
  refine congrArg (fun v => (X v : MvPolynomial (Fin N × Fin N) K)) (Prod.ext ?_ (Fin.ext rfl))
  simp only [lxRho, Formalism.BranchingDeterminantCap.rowsB]
  split_ifs <;> first | exact Fin.ext rfl | exact Fin.ext (by simp [iL])
variable {K}
theorem lx_detShift_N (lam : DomWeight N) : lam.detShift = lam.w (iL hN) := by
  unfold DomWeight.detShift
  rw [dif_pos (by omega)]
  congr 1
  exact Fin.ext (by simp [iL]; omega)
theorem lx_detShift_n (sg : DomWeight n) (hn : 0 < n) : sg.detShift = sg.w ⟨n - 1, by omega⟩ := by
  unfold DomWeight.detShift
  rw [dif_pos hn]
variable (lam : DomWeight N) (sg : DomWeight n)
theorem lx_il (hI : Interlace hN lam sg) (hS : SameShift lam sg) : Formalism.BranchingDeterminantCap.bmIL (lamN hN lam) sg.natW := by
  intro i
  have hi := hI i
  unfold aBr bBr at hi
  have hn : 0 < n := by have := i.2; omega
  have hd : sg.detShift = lam.detShift := hS
  have e1 := lx_detShift_N hN lam
  have e2 := lx_detShift_n (N := N) sg hn
  have hlast : sg.w ⟨n - 1, by omega⟩ ≤ sg.w i := sg.anti (Fin.le_def.2 (by show i.val ≤ n - 1; omega))
  have hlamL : lam.w (iL hN) ≤ lam.w (iS hN i) := lam.anti (Fin.le_def.2 (by show i.val + 1 ≤ n; omega))
  refine ⟨?_, ?_⟩
  · simp only [lamN, DomWeight.natW]
    omega
  · unfold Formalism.GradedWeylDivisibility.nuNext
    split_ifs with h
    · simp only [lamN]
      have e3 : iC hN ⟨i.val + 1, h⟩ = iS hN i := Fin.ext rfl
      rw [e3]
      simp only [DomWeight.natW]
      omega
    · exact Nat.zero_le _
theorem lx_expA (hI : Interlace hN lam sg) (hS : SameShift lam sg) (i : Fin n) :
    (aBr hN lam sg i).toNat = sg.natW i - Formalism.GradedWeylDivisibility.nuNext (lamN hN lam) i := by
  have hi := hI i
  unfold aBr bBr at hi
  have hn : 0 < n := by have := i.2; omega
  have hd : sg.detShift = lam.detShift := hS
  have e1 := lx_detShift_N hN lam
  have e2 := lx_detShift_n (N := N) sg hn
  have hlast : sg.w ⟨n - 1, by omega⟩ ≤ sg.w i := sg.anti (Fin.le_def.2 (by show i.val ≤ n - 1; omega))
  have hlamL : lam.w (iL hN) ≤ lam.w (iS hN i) := lam.anti (Fin.le_def.2 (by show i.val + 1 ≤ n; omega))
  unfold aBr Formalism.GradedWeylDivisibility.nuNext
  split_ifs with h
  · simp only [lamN, DomWeight.natW]
    have e3 : iC hN ⟨i.val + 1, h⟩ = iS hN i := Fin.ext rfl
    rw [e3]
    omega
  · have e4 : iS hN i = iL hN := Fin.ext (by simp [iS, iL]; omega)
    have e5 : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [e4]
    simp only [DomWeight.natW]
    have e6 : sg.w i = sg.w ⟨n - 1, by omega⟩ := congrArg sg.w e5
    omega
theorem lx_expB (hI : Interlace hN lam sg) (hS : SameShift lam sg) (i : Fin n) :
    (bBr hN lam sg i).toNat = lamN hN lam i - sg.natW i := by
  have hi := hI i
  unfold aBr bBr at hi
  have hn : 0 < n := by have := i.2; omega
  have hd : sg.detShift = lam.detShift := hS
  have e1 := lx_detShift_N hN lam
  have e2 := lx_detShift_n (N := N) sg hn
  have hlast : sg.w ⟨n - 1, by omega⟩ ≤ sg.w i := sg.anti (Fin.le_def.2 (by show i.val ≤ n - 1; omega))
  unfold bBr
  simp only [lamN, DomWeight.natW]
  omega
theorem lx_xi_rename (hI : Interlace hN lam sg) (hS : SameShift lam sg) :
    rename (lxRho hN) (Formalism.BranchingDeterminantCap.xiB K (lamN hN lam) sg.natW) = xiBr K hN lam sg := by
  unfold Formalism.BranchingDeterminantCap.xiB xiBr
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_pow, lx_rename_minorA, lx_rename_minorB, lx_expA hN lam sg hI hS, lx_expB hN lam sg hI hS]
end One
section Ten
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
open Classical in

def lxW (τ : ι) : ι × Fin N × Fin N → ℕ := fun v => if v.1 = τ ∧ v.2.1 = iL hN then v.2.2.val + 1 else 0
def LxLow (τ : ι) (D : ℤ) (P : Pol K ι N) : Prop := ∀ M ∈ P.support, ((Finsupp.weight (lxW hN τ) M : ℕ) : ℤ) < D
def lxR (τ : ι) (v : Fin (n + 1) × Fin n) : ι × Fin N × Fin N := (τ, lxRho hN v)
end Ten
section Assembly
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
variable (lam : ι → DomWeight N) (sg : ι → DomWeight n)
end Assembly
section Const
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
def lxLamF (lam : DomWeight N) : Fin (n + 1) → ℤ := fun a => lam.w (Fin.cast hN.symm a)
variable (lam : ι → DomWeight N) (sg : ι → DomWeight n)
end Const
section Open
variable (K : Type) [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
  (lam : ι → DomWeight N) (sg : ι → DomWeight n)
def XiTenMem : Prop := xiTen hN K lam sg ∈ VV K lam
def ProjFixesH : Prop := (projVV sg (hTen K sg) : Pol K ι n) = hTen K sg
end Open
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
section Mem
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
theorem lm_ten_mem {k : ℕ} (lam : ι → DomWeight k) (f : ι → MvPolynomial (Fin k × Fin k) K)
    (hf : ∀ τ, f τ ∈ nablaSq K k (lam τ)) : ten f ∈ VV K lam := by
  unfold VV Formalism.GradedWeylDivisibility.tensorLat ten
  exact Submodule.subset_span ⟨f, hf, rfl⟩
def lmExt : (Fin n → ℕ) →+ (Fin N → ℕ) where
  toFun w a := if h : a.val < n then w ⟨a.val, h⟩ else 0
  map_zero' := by funext a; simp
  map_add' w w' := by funext a; simp only [Pi.add_apply]; split_ifs <;> simp
theorem lm_colW (v : Fin (n + 1) × Fin n) :
    Formalism.GradedWeylDivisibility.colW N N (lxRho hN v) = lmExt (N := N) (Formalism.GradedWeylDivisibility.colW (n + 1) n v) := by
  funext a
  simp only [Formalism.GradedWeylDivisibility.colW, lxRho, lmExt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs with h
  · simp only [Pi.single_apply]
    congr 1
    apply propext
    constructor
    · intro e; subst e; exact Fin.ext (by simp [iC])
    · intro e; exact Fin.ext (by rw [← e]; simp [iC])
  · rw [Pi.single_apply, if_neg]
    intro e
    apply h
    rw [e]
    simp [iC]
theorem lm_weight_map (w : Fin N × Fin N → (Fin N → ℕ)) (m : Fin (n + 1) × Fin n →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain (lxRho hN) m) = Finsupp.weight (w ∘ lxRho hN) m := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl
theorem lm_weight_ext (m : Fin (n + 1) × Fin n →₀ ℕ) :
    Finsupp.weight (Formalism.GradedWeylDivisibility.colW N N ∘ lxRho hN) m = lmExt (N := N) (Finsupp.weight (Formalism.GradedWeylDivisibility.colW (n + 1) n) m) := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_nsmul, Function.comp_apply, lm_colW]
theorem lm_natW (lam : DomWeight N) : lmExt (N := N) (lamN hN lam) = lam.natW := by
  funext a
  simp only [lmExt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, lamN, DomWeight.natW]
  split_ifs with h
  · congr 2
  · have ha : a = iL hN := Fin.ext (by simp [iL]; have := a.2; omega)
    rw [ha, lx_detShift_N hN lam]
    simp
theorem lm_colAdd (l' j' : Fin n) :
    (Formalism.GradedWeylDivisibility.colAddGen K (r := N) (iC hN l') (iC hN j')).comp (rename (lxRho hN)) =
      (rename (Option.map (lxRho hN))).comp (Formalism.GradedWeylDivisibility.colAddGen K (r := n + 1) l' j') := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, rename_X, Formalism.GradedWeylDivisibility.colAddGen, aeval_X]
  have hj : (lxRho hN v).2 = iC hN j' ↔ v.2 = j' := ⟨fun h => iC_inj hN h, fun h => by rw [← h]; rfl⟩
  by_cases h : v.2 = j'
  · rw [if_pos (hj.2 h), if_pos h]
    simp [rename_X, lxRho]
  · rw [if_neg (fun h' => h (hj.1 h')), if_neg h]
    simp [rename_X]
theorem lm_colAdd_last (l : Fin N) :
    (Formalism.GradedWeylDivisibility.colAddGen K (r := N) l (iL hN)).comp (rename (lxRho hN)) =
      (rename (some : Fin N × Fin N → Option (Fin N × Fin N))).comp (rename (lxRho hN)) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, rename_X, Formalism.GradedWeylDivisibility.colAddGen, aeval_X]
  rw [if_neg]
  exact lx_iC_ne_iL hN v.2
theorem lm_rename_mem (lam : DomWeight N) (G : MvPolynomial (Fin (n + 1) × Fin n) K)
    (hG : G ∈ Formalism.GradedWeylDivisibility.dualWeyl K (n + 1) n (lamN hN lam)) : rename (lxRho hN) G ∈ nablaSq K N lam := by
  unfold nablaSq
  rw [Formalism.GradedWeylDivisibility.mem_dualWeyl_iff] at hG ⊢
  refine ⟨?_, fun l j hlj => ?_⟩
  · intro m hm
    rw [← lm_natW hN lam]
    obtain ⟨m', hm', rfl⟩ : ∃ m' ∈ G.support, Finsupp.mapDomain (lxRho hN) m' = m := by
      have := support_rename_of_injective (lxRho_inj hN) (p := G)
      have hm2 : m ∈ (rename (lxRho hN) G).support := mem_support_iff.mpr hm
      rw [this, Finset.mem_image] at hm2
      exact hm2
    rw [lm_weight_map, lm_weight_ext, hG.1 (mem_support_iff.mp hm')]
  · by_cases hj : j = iL hN
    · subst hj
      have := congrArg (fun φ => φ G) (lm_colAdd_last hN (K := K) l)
      simpa [AlgHom.comp_apply, rename_rename] using this
    · obtain ⟨j', rfl⟩ := lx_eq_iC_of_ne hN j hj
      have hl : l ≠ iL hN := by
        intro e; subst e
        have h1 := Fin.lt_def.mp hlj
        have h2 : (iC hN j').val = j'.val := rfl
        have h3 : (iL hN).val = n := rfl
        have h4 := j'.2
        omega
      obtain ⟨l', rfl⟩ := lx_eq_iC_of_ne hN l hl
      have hlj' : l' < j' := Fin.lt_def.mpr (Fin.lt_def.mp hlj)
      have h1 := congrArg (fun φ => φ G) (lm_colAdd hN (K := K) l' j')
      simp only [AlgHom.comp_apply] at h1
      rw [h1, hG.2 l' j' hlj', rename_rename, rename_rename]
      rfl
theorem xiBr_mem (lam : DomWeight N) (sg : DomWeight n) (hI : Interlace hN lam sg) (hS : SameShift lam sg) :
    xiBr K hN lam sg ∈ nablaSq K N lam := by
  rw [← lx_xi_rename hN lam sg hI hS]
  exact lm_rename_mem hN lam _ (Formalism.BranchingDeterminantCap.bmLift_xi (R := K) _ _ (lx_il hN lam sg hI hS)).1
theorem xiTen_mem (lam : ι → DomWeight N) (sg : ι → DomWeight n) (hI : InterlaceAll hN lam sg)
    (hS : SameShiftAll lam sg) : XiTenMem K hN lam sg :=
  lm_ten_mem lam _ fun τ => xiBr_mem hN (lam τ) (sg τ) (hI τ) (hS τ)
end Mem
section NonVanish
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
end NonVanish
end Formalism.L2.Ker
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
section Inhabit
def periodOf {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc) (Pt : Type) {N n : ℕ}
    (hN : N = n + 1) (lam : ι → DomWeight N) (sg : ι → DomWeight n) (t : ι → ℂˣ) : PeriodMap R C where
  Mt := ℂ
  Wz := Pt → VV ℂ lam
  evz := 0
  Wrow := Pt → VV ℂ sg
  lowerMap := lowerFn hN lam sg Pt fun τ => (t τ : ℂ)
  period := 0
def lowerShapeOf {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc) (Pt : Type) {N n : ℕ}
    (hN : N = n + 1) (lam : ι → DomWeight N) (sg : ι → DomWeight n) (t : ι → ℂˣ) :
    LowerShape (periodOf C Pt hN lam sg t) Pt hN lam sg t where
  iz := LinearEquiv.refl ℂ _
  ir := LinearEquiv.refl ℂ _
  comm _ := rfl
def periodTwice {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc) (Pt : Type) {N n : ℕ}
    (hN : N = n + 1) (lam : ι → DomWeight N) (sg : ι → DomWeight n) (t : ι → ℂˣ) : PeriodMap R C where
  Mt := ℂ
  Wz := Pt → VV ℂ lam
  evz := 0
  Wrow := Pt → VV ℂ sg
  lowerMap := (2 : ℂ) • lowerFn hN lam sg Pt fun τ => (t τ : ℂ)
  period := 0
def lowerShapeTwice {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc) (Pt : Type) {N n : ℕ}
    (hN : N = n + 1) (lam : ι → DomWeight N) (sg : ι → DomWeight n) (t : ι → ℂˣ) :
    LowerShape (periodTwice C Pt hN lam sg t) Pt hN lam sg t where
  iz := LinearEquiv.refl ℂ _
  ir := LinearEquiv.smulOfNeZero ℂ _ (2⁻¹ : ℂ) (by norm_num)
  comm x := by
    show (2⁻¹ : ℂ) • ((2 : ℂ) • lowerFn hN lam sg Pt (fun τ => (t τ : ℂ)) x) = lowerFn hN lam sg Pt (fun τ => (t τ : ℂ)) x
    rw [smul_smul]; norm_num
end Inhabit
section Small
def wt10 : DomWeight 2 := ⟨![1, 0], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩
def wt0 : DomWeight 1 := ⟨![0], by intro a b _; fin_cases a; fin_cases b; simp⟩
def weightTwoOneZero : DomWeight 3 := ⟨![2, 1, 0], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩
def weightTwoZeroZero : DomWeight 3 := ⟨![2, 0, 0], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩
end Small
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
end Chain
end Formalism.L2.Ker
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
section Norm
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
  (lam : ι → DomWeight N) (sg : ι → DomWeight n)
end Norm
end Formalism.L2.Ker
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
section ShiftTr
open Formalism.MainNotions.product_first_zeroth_parts
end ShiftTr
section NZ
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
  (lam : ι → DomWeight N) (sg : ι → DomWeight n)
end NZ
section ShapeNe
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
end ShapeNe
section Comparison₂
open Formalism.MainNotions.product_first_zeroth_parts
variable {ι : Type} [Fintype ι]
end Comparison₂
section GlobalTheory
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
def raiseOne (c : Fin n → ℕ) (g : MvPolynomial (Fin n × Fin n) K) : MvPolynomial (Fin N × Fin N) K :=
  (∏ s : Fin n, (X (iL hN, iC hN s) : MvPolynomial (Fin N × Fin N) K) ^ c s) * rename (fun v => (iC hN v.1, iC hN v.2)) g
variable [CharZero K] (sg : ι → DomWeight n)
def prCoefOne (s : DomWeight n) (c : Fin n → ℕ) (F : MvPolynomial (Fin N × Fin N) K) : MvPolynomial (Fin n × Fin n) K :=
  (toUnit K n).symm (projVV (fun _ : Unit => s) (coefLast hN (fun _ : Unit => c) (toUnit K N F)) : Pol K Unit n)
variable (lam : ι → DomWeight N)
end GlobalTheory
section FinTwoTypeFamily
open Formalism.MainNotions.product_first_zeroth_parts
variable {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1) (lam : ι → DomWeight N) (sg : ι → DomWeight n)
end FinTwoTypeFamily
section OneP
variable {K : Type} [Field K] [CharZero K] {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
end OneP
section RecP
open Formalism.MainNotions.product_first_zeroth_parts
end RecP
end Formalism.L2.Ker
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
section Emb
variable {K : Type} [Field K] {N n : ℕ} (hN : N = n + 1)
end Emb
section Equiv
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
def embAll (g : ι → GL (Fin n) K) : ι → GL (Fin N) K := fun τ => Formalism.MainNotions.PrimeDegreeVariant.embGL K n N hN.symm (g τ)
variable (lam : ι → DomWeight N) (sg : ι → DomWeight n)
variable [CharZero K]
end Equiv
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
def rE (K : Type) [Field K] (r n : ℕ) (a a' : Fin r) :
    Derivation K (MvPolynomial (Fin r × Fin n) K) (MvPolynomial (Fin r × Fin n) K) :=
  mkDerivation K fun v => if v.1 = a' then X (a, v.2) else 0
def pOne (K : Type) [Field K] {N n : ℕ} (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n) :
    MvPolynomial (Fin N × Fin N) K :=
  rename (fun v : Fin n × Fin n => (iC hN v.1, iC hN v.2)) (extremal K n sg) *
    ∏ s : Fin n, X (iL hN, iC hN s) ^ (bBr hN lam sg s).toNat
def IsHwRow {K : Type} [Field K] {N n : ℕ} (hN : N = n + 1) (sg : DomWeight n) (f : MvPolynomial (Fin N × Fin N) K) : Prop :=
  (∀ a a' : Fin n, a < a' → rE K N N (iC hN a) (iC hN a') f = 0) ∧
    ∀ a : Fin n, rE K N N (iC hN a) (iC hN a) f = (sg.natW a : K) • f
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
section Slice
variable {K : Type} [Field K] [CharZero K] {N n : ℕ} (hN : N = n + 1)
def hwASlice (ν : Fin N → ℕ) (ρ : Fin n → ℕ) (m : Fin N × Fin N →₀ ℕ) : Prop :=
  (∀ a j : Fin N, a ≠ iL hN → a ≠ j → m (a, j) = 0) ∧ (∀ a : Fin n, rowDeg m (iC hN a) = ρ a) ∧
    ∀ s : Fin N, ∑ a : Fin N, m (a, s) = ν s
open Classical in

def hwAw : Fin N × Fin N → ℕ := fun v => if v.1 = v.2 ∧ v.1 ≠ iL hN then 1 else 0
end Slice
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
section Gen
variable {K : Type} [Field K]
end Gen
section BPlevel
variable {K : Type} [Field K] {n : ℕ}
variable {N : ℕ} (hN : N = n + 1)
end BPlevel
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
section TenStep
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
  (lam : ι → DomWeight N) (sg : ι → DomWeight n)
end TenStep
end Formalism.L2.Ker
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
section A
variable {K : Type} [Field K] {σ : Type}
end A
section B
variable {K : Type} [Field K] {r n : ℕ}
end B
section C
variable {K : Type} [Field K] [CharZero K] {N : ℕ}
variable {n : ℕ}
end C
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
end Formalism.L2.Ker
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
section BrEquiv
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
variable [CharZero K] (lam : ι → DomWeight N) (sg : ι → DomWeight n)
def lastAll (N : ℕ) (a : ι → Kˣ) : ι → GL (Fin N) K := fun τ => Formalism.MainNotions.PrimeDegreeVariant.lastGL K N (a τ)
end BrEquiv
section OneEquiv
variable {K : Type} [Field K] {N n : ℕ} (hN : N = n + 1)
variable [CharZero K] (l : DomWeight N) (s : DomWeight n)
end OneEquiv
section RecP4
open Formalism.MainNotions.product_first_zeroth_parts
end RecP4
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
def in_ioOne (K : Type) [Field K] {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n) :
    MvPolynomial (Fin n × Fin n) K →ₗ[K] MvPolynomial (Fin N × Fin N) K :=
  ioConst hN K (fun _ : Unit => l) (fun _ : Unit => s) •
    ((toUnit K N).symm.toLinearMap ∘ₗ (VV K (fun _ : Unit => l)).subtype ∘ₗ projVV (fun _ : Unit => l) ∘ₗ
      raise hN (bExp hN (fun _ : Unit => l) (fun _ : Unit => s)) ∘ₗ (toUnit K n).toLinearMap)
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap
def inB_Comm {n : ℕ} (A : Module.End ℤ (BP ℤ n)) (B : Module.End ℚ (BP ℚ n)) : Prop :=
  ∀ p, map (Int.castRingHom ℚ) (A p) = B (map (Int.castRingHom ℚ) p)
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
def inC_mat {r : ℕ} (a b : Fin r) (t : ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  fun c d => (if c = d then 1 else 0) + (if c = b ∧ d = a then t else 0)
section Ident
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
end Ident
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
section D
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
def inD_IoInt : Prop :=
  ∀ v₀ ∈ nablaSq ℤ n s, ∃ w₀ : MvPolynomial (Fin N × Fin N) ℤ,
    in_ioOne ℚ hN l s (map (Int.castRingHom ℚ) v₀) = map (Int.castRingHom ℚ) w₀
end D
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
section E
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
end E
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
section NmA
variable {N n : ℕ} (hN : N = n + 1)
def nmR (c : Fin n → ℕ) : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin N × Fin N) ℂ :=
  LinearMap.mulLeft ℂ (∏ s : Fin n, (X (iL hN, iC hN s) : MvPolynomial (Fin N × Fin N) ℂ) ^ c s) ∘ₗ
    (rename (fun v : Fin n × Fin n => (iC hN v.1, iC hN v.2))).toLinearMap
def nmJ (l : DomWeight N) (c : Fin n → ℕ) : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin N × Fin N) ℂ :=
  (toUnit ℂ N).symm.toLinearMap ∘ₗ (VV ℂ (fun _ : Unit => l)).subtype ∘ₗ projVV (fun _ : Unit => l) ∘ₗ
    (toUnit ℂ N).toLinearMap ∘ₗ nmR hN c
def nmB (l : DomWeight N) (s : DomWeight n) : Fin n → ℕ := fun i => (bBr hN l s i).toNat
def nmExt (g : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.fromBlocks g 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)).submatrix
    (finSumFinEquiv.trans (finCongr hN.symm)).symm (finSumFinEquiv.trans (finCongr hN.symm)).symm
end NmA
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL Formalism.BranchingDeterminantCap
section NmB
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
end NmB
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL Formalism.BranchingDeterminantCap
section NmC
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
end NmC
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL Formalism.BranchingDeterminantCap
section NmD
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
end NmD
section NmRec
open Formalism.MainNotions.product_first_zeroth_parts
end NmRec
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL Formalism.BranchingDeterminantCap
section NmE
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
end NmE
end Formalism.L2.Ker
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL Formalism.BranchingDeterminantCap
section NmF
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
end NmF
section NmRec2
open Formalism.MainNotions.product_first_zeroth_parts
end NmRec2
end Formalism.L2.Ker
namespace Formalism.L2.Ker
section Final
open Formalism.MainNotions.product_first_zeroth_parts
end Final
end Formalism.L2.Ker
namespace Formalism.L2.Ker
section At
open Formalism.MainNotions.product_first_zeroth_parts
section BlkCalc
variable {ι : Type} [Fintype ι]
def ta_sqActL {n : ℕ} (l : Formalism.BasicNotions.DomWeight n) (g : GL (Fin n) ℂ) :
    MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ :=
  Formalism.BasicNotions.detPow ℂ n g l.detShift • (Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) (g : Matrix (Fin n) (Fin n) ℂ).transpose).toLinearMap
end BlkCalc
section TieAt
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word}
  {coM : D.what₂.places.Pl → (D.fm u).clsP → (((D.mem u).C.Y D.R.m → ℂ) →ₗ[ℂ]
    MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ)}
  {gP : D.what₂.places.Pl → (D.fm u).clsP → D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ}
end TieAt
section Kill
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
end Kill
end At
end Formalism.L2.Ker
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.MainNotions.product_first_zeroth_parts
section Eps
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word}
end Eps
end Formalism.L2.Ker


