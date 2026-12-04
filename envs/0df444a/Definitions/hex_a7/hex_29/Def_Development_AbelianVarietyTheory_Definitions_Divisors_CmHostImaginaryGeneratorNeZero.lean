-- Prove2me | Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:31:24.828151+00:00
-- url     : https://prove2.me/theorems/a729bde2-b8da-57d9-bcc7-6ec37814da2f
-- title:
--   Cm Host Imaginary Generator Ne Zero
-- statement:
--   Definitions and structural lemmas for Cm Host Imaginary Generator Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CmHostImaginaryGeneratorNeZero.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Theorems.hex_44.hex_56.Thm_Formalism_BasicNotions_Host_sqrtMinusD_sq
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_72.hex_54.Thm_Formalism_L2_DIV_FirstCols_isom
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem cmHost_imaginaryGenerator_ne_zero : D.host.xi0 ≠ 0 := by
  have h1 : (Ideal.absNorm D.host.ccK : D.host.E) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.2 D.host.ccK_ne_bot)
  have h2 : D.host.sqrtMinusD ≠ 0 := by
    intro h
    have := D.host.sqrtMinusD_sq
    rw [h] at this
    have hd : (D.host.d : D.host.E) ≠ 0 := by
      have := D.host.qd_big.2
      exact_mod_cast (by omega : D.host.d ≠ 0)
    apply hd
    linear_combination this
  unfold Formalism.BasicNotions.Host.xi0
  exact div_ne_zero (by norm_num) (mul_ne_zero h1 h2)
@[reducible] def negSp (V : HSp D) : HSp D where
  V := V.V
  hT := -V.hT
  herm := ⟨fun x y => by
    simp only [LinearMap.neg_apply, map_neg]
    rw [V.herm.eq]⟩
  nondeg := ⟨fun x hx => V.nondeg.1 x fun y => by simpa using hx y, fun y hy => V.nondeg.2 y fun x => by simpa using hy x⟩
  rank := V.rank
  rank_eq := V.rank_eq
  frame := V.frame
  sig := fun τ => (V.sig τ).swap
  L0 := V.L0
  standardTuple_isLattice := V.standardTuple_isLattice
  baseLattice_isUnimodular := by
    have h := V.baseLattice_isUnimodular
    unfold Formalism.HermitianLatticesTheory.IsUnimodular Formalism.HermitianLatticesTheory.dual Formalism.E.hdual at h ⊢
    refine Eq.trans ?_ h
    ext x
    simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.neg_apply, neg_mem_iff]
theorem HR_neg (V : HSp D) :
    HR (AF D.host.F) D.sp.cm.sig V.gram = HR (AF D.host.F) D.sp.cm.sig (negSp V).gram := by
  ext g
  have e : JR (F := D.host.F) (AF D.host.F) (-V.gram) = -JR (F := D.host.F) (AF D.host.F) V.gram := by
    ext i j; simp [JR]
  show Formalism.UG.cT _ g.1 * JR (AF D.host.F) V.gram * g.1 = JR (AF D.host.F) V.gram ↔
    Formalism.UG.cT _ g.1 * JR (AF D.host.F) (-V.gram) * g.1 = JR (AF D.host.F) (-V.gram)
  rw [e, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
def negGA (V : HSp D) : GA D V ≃* GA D (negSp V) := MulEquiv.subgroupCongr (HR_neg V)
variable (D) in

structure LSp where

  sp : HSp D

  lat : Submodule (𝓞 D.host.E) (Fin sp.rank → D.host.E)
structure LSp.IsV (X : LSp D) (ν q : ℕ) : Prop where

  rank : X.sp.rank = ν

  sigOK : X.sp.SigOK

  sig : ∀ τ, X.sp.sig τ = (ν - q, q)

  sd : IsSelfDualC X.sp X.lat
def antiDiagonalSignGramMatrix {R : Type} [Zero R] [One R] (c : ℕ) (ε : R) : Matrix (Fin c) (Fin c) R :=
  fun p q => if p.1 + q.1 + 1 = c then (if p = q then ε else 1) else 0
structure HermitianOrthogonalExtensionData (A B : HSp D) (c : ℕ) (ε : D.host.E) where

  ι : A.V →ₗ[D.host.E] B.V

  isom : HSpace.IsIsomEmb A B ι

  a : Matrix (Fin B.rank) (Fin c) D.host.E

  gram : Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) a * B.gram * a = antiDiagonalSignGramMatrix c ε

  perp : Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (frameMat B A ι) * B.gram * a = 0

  rank : A.rank + c = B.rank
def sumLat {n k c : ℕ} (M : Matrix (Fin n) (Fin k) D.host.E) (Λ : Submodule (𝓞 D.host.E) (Fin k → D.host.E))
    (a : Matrix (Fin n) (Fin c) D.host.E) (𝔟 : Fin c → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) :
    Submodule (𝓞 D.host.E) (Fin n → D.host.E) where
  carrier := {x | ∃ y ∈ Λ, ∃ u : Fin c → D.host.E, (∀ p, u p ∈ 𝔟 p) ∧ x = M *ᵥ y + a *ᵥ u}
  zero_mem' := ⟨0, Λ.zero_mem, 0, fun p => (𝔟 p).zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, u, hu, rfl⟩ ⟨y', hy', u', hu', rfl⟩
    refine ⟨y + y', Λ.add_mem hy hy', u + u', fun p => (𝔟 p).val.add_mem (hu p) (hu' p), ?_⟩
    rw [mulVec_add, mulVec_add]; abel
  smul_mem' := by
    rintro r _ ⟨y, hy, u, hu, rfl⟩
    refine ⟨r • y, Λ.smul_mem r hy, r • u, fun p => (𝔟 p).val.smul_mem r (hu p), ?_⟩
    rw [mulVec_smul, mulVec_smul, smul_add]
def stairId (𝔞 𝔞' : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) (c : ℕ) (p : Fin c) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E :=
  𝔞 ^ (c - p.1) * (𝔞' ^ (p.1 + 1))⁻¹
namespace HermitianOrthogonalExtensionData
variable {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε)
def lat (Λ : Submodule (𝓞 D.host.E) (Fin A.rank → D.host.E)) (𝔟 : Fin c → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) :
    Submodule (𝓞 D.host.E) (Fin B.rank → D.host.E) :=
  sumLat (frameMat B A d.ι) Λ d.a 𝔟
def iso (ρ : ℕ) (h : 2 * ρ ≤ c) : Matrix (Fin B.rank) (Fin ρ) D.host.E :=
  d.a.submatrix id (Fin.castLE (by omega))
theorem gram_sub {k l : ℕ} (f : Fin k → Fin c) (g : Fin l → Fin c) :
    Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (d.a.submatrix id f) * B.gram * d.a.submatrix id g =
      (antiDiagonalSignGramMatrix c ε).submatrix f g := by
  rw [← d.gram]; rfl
theorem isIsoSub_iso (ρ : ℕ) (h : 2 * ρ ≤ c) : IsIsoSub B (d.iso ρ h) := by
  refine ⟨?_, ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun u hu i => ?_
    have h1 : d.iso ρ h *ᵥ u = 0 := by
      rw [← hu]; funext k; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have h2 := d.gram_sub (fun q : Fin ρ => (Fin.castLE (by omega) q : Fin c).rev) (Fin.castLE (by omega) : Fin ρ → Fin c)
    have h3 : (antiDiagonalSignGramMatrix c ε).submatrix (fun q : Fin ρ => (Fin.castLE (by omega) q : Fin c).rev)
        (Fin.castLE (by omega) : Fin ρ → Fin c) = 1 := by
      refine Matrix.ext fun p q => ?_
      have := p.2; have := q.2
      simp only [submatrix_apply, antiDiagonalSignGramMatrix, Fin.val_rev, Fin.val_castLE, one_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    have h4 := congrArg (· *ᵥ u) (h2.trans h3)
    simp only [one_mulVec, ← mulVec_mulVec] at h4
    rw [show d.a.submatrix id (Fin.castLE (by omega) : Fin ρ → Fin c) = d.iso ρ h from rfl, h1, mulVec_zero,
      mulVec_zero] at h4
    exact (congrFun h4 i).symm
  · refine (d.gram_sub _ _).trans ?_
    refine Matrix.ext fun p q => ?_
    have := p.2; have := q.2
    simp only [submatrix_apply, antiDiagonalSignGramMatrix, Fin.val_castLE, Matrix.zero_apply]
    rw [if_neg (by omega)]
def besDat (hε : ε ≠ 0) (ρ : ℕ) (h : c = 2 * ρ + 1) : BesDat A B d.ι where
  ρ := ρ
  codim := by have := d.rank; omega
  e := d.iso ρ (by omega)
  e_iso := d.isIsoSub_iso ρ _
  e_perp := by
    refine Matrix.ext fun i j => ?_
    exact congrFun (congrFun d.perp i) (Fin.castLE (by omega) j)
  z := fun k => d.a k ⟨ρ, by omega⟩
  z_perpA := by
    funext i
    exact congrFun (congrFun d.perp i) ⟨ρ, by omega⟩
  z_perpE := by
    funext i
    have h1 := congrFun (congrFun d.gram (Fin.castLE (by omega) i)) ⟨ρ, by omega⟩
    refine h1.trans ?_
    have := i.2
    simp only [antiDiagonalSignGramMatrix, Fin.val_castLE, Pi.zero_apply]
    rw [if_neg (by omega)]
  z_ne := by
    have h1 := congrFun (congrFun d.gram ⟨ρ, by omega⟩) ⟨ρ, by omega⟩
    simp only [antiDiagonalSignGramMatrix, if_true] at h1
    rw [if_pos (by omega)] at h1
    intro h0
    apply hε
    rw [← h1, ← h0, Formalism.UG.hform, Finset.sum_comm]
    simp only [Matrix.mul_apply, Finset.sum_mul, Formalism.UG.cT, transpose_apply, map_apply]
  c := fun _ => D.host.xi0
  c_ne := fun _ => cmHost_imaginaryGenerator_ne_zero
  y := 1
end HermitianOrthogonalExtensionData
section Cong
open Formalism.L2.Herm Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
def congLev (hc : CMData F E) (J : Matrix (Fin n) (Fin n) E) (Λ : Submodule (𝓞 E) (Fin n → E)) (𝔪 : Ideal (𝓞 E)) :
    Subgroup (GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) where
  carrier := {g | g ∈ UA hc J ∧ g ∈ Formalism.UG.stabGL (hatL (F := F) Λ) ∧
    ∀ x ∈ hatL (F := F) Λ, g.1 *ᵥ x - x ∈ hatL (F := F) (𝔪 • Λ)}
  one_mem' := ⟨Subgroup.one_mem _, Subgroup.one_mem _, fun x _ => by simp⟩
  mul_mem' := by
    rintro g h ⟨g1, g2, g3⟩ ⟨h1, h2, h3⟩
    refine ⟨Subgroup.mul_mem _ g1 h1, Subgroup.mul_mem _ g2 h2, fun x hx => ?_⟩
    have := Submodule.add_mem _ (g3 _ ((h2 x).1 hx)) (h3 x hx)
    rw [Units.val_mul, ← mulVec_mulVec]
    simpa using this
  inv_mem' := by
    rintro g ⟨g1, g2, g3⟩
    refine ⟨Subgroup.inv_mem _ g1, Subgroup.inv_mem _ g2, fun x hx => ?_⟩
    have := Submodule.neg_mem _ (g3 _ ((Subgroup.inv_mem _ g2 x).1 hx))
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec, neg_sub] at this
    exact this
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
end Cong
def homLat {m n : ℕ} (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)) :
    Submodule (𝓞 D.host.E) (Matrix (Fin m) (Fin n) D.host.E) where
  carrier := {x | ∀ y ∈ Λ, x *ᵥ y ∈ Λ'}
  zero_mem' := fun y _ => by simp
  add_mem' := fun hx hx' y hy => by rw [add_mulVec]; exact Λ'.add_mem (hx y hy) (hx' y hy)
  smul_mem' := fun r x hx y hy => by rw [smul_mulVec]; exact Λ'.smul_mem r (hx y hy)
def Cos {m n : ℕ} (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E))
    (𝔪 : Ideal (𝓞 D.host.E)) : Type :=
  homLat Λ Λ' ⧸ (𝔪 • ⊤ : Submodule (𝓞 D.host.E) (homLat Λ Λ'))
def Cos.mk {m n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} {Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)}
    (𝔪 : Ideal (𝓞 D.host.E)) (x : homLat Λ Λ') : Cos Λ Λ' 𝔪 := Submodule.Quotient.mk x
instance {m n : ℕ} (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E))
    (𝔪 : Ideal (𝓞 D.host.E)) : Inhabited (Cos Λ Λ' 𝔪) := ⟨Cos.mk 𝔪 0⟩
def hatMx {m n : ℕ} (M : Submodule (𝓞 D.host.E) (Matrix (Fin m) (Fin n) D.host.E)) : AddSubgroup (Mx D m n) :=
  AddSubgroup.closure {w | ∃ α ∈ intAf D.host.F, ∃ x ∈ M,
    w = Matrix.of fun i j => (pairA D.host.F 0 α) ⊗ₜ[D.host.F] x i j}
def cosSet (e : AE D) {m n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    {Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)} {𝔪 : Ideal (𝓞 D.host.E)} (κ : Cos Λ Λ' 𝔪) : Set (Mx D m n) :=
  {x | IsHalf e x ∧ ∃ x₀ : homLat Λ Λ', Cos.mk 𝔪 x₀ = κ ∧
    x - e • (x₀ : Matrix (Fin m) (Fin n) D.host.E).map (incA D) ∈ hatMx (𝔪 • homLat Λ Λ')}
def cosInd (e : AE D) {m n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    {Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)} {𝔪 : Ideal (𝓞 D.host.E)} (κ : Cos Λ Λ' 𝔪) : Mx D m n → ℂ :=
  (cosSet e κ).indicator 1
example : antiDiagonalSignGramMatrix 3 (-1 : ℤ) = !![0, 0, 1; 0, -1, 0; 1, 0, 0] := by decide
example : antiDiagonalSignGramMatrix 4 (-1 : ℤ) = !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] := by decide
abbrev diagSp (D : D7) (n : ℕ) (neg : Fin n → Bool) (p q : ℕ) : HSp D := Examples₂.stdSpace Examples₂.star_isIntegral n neg p q
theorem diagSp_gram (n : ℕ) (neg : Fin n → Bool) (p q : ℕ) :
    (diagSp D n neg p q).gram = Matrix.diagonal fun i : Fin n => (Examples₂.sgn (neg i) : D.host.E) :=
  Matrix.ext fun i j => Examples₂.stdSpace_gram_apply _ n neg p q i j
def exDec (D : D7) : HermitianOrthogonalExtensionData (diagSp D 0 ![] 0 0) (diagSp D 3 ![false, true, true] 1 2) 3 (-1) where
  ι := 0
  isom := fun x y => by
    have : x = 0 := funext fun i => i.elim0
    subst this; simp
  a := (!![1, 0, 1 / 2; 1, 0, -1 / 2; 0, 1, 0] : Matrix (Fin 3) (Fin 3) D.host.E)
  gram := by
    rw [diagSp_gram]
    show Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (!![1, 0, 1 / 2; 1, 0, -1 / 2; 0, 1, 0] : Matrix (Fin 3) (Fin 3) D.host.E) *
      (Matrix.diagonal fun i : Fin 3 => (Examples₂.sgn (![false, true, true] i) : D.host.E)) *
      (!![1, 0, 1 / 2; 1, 0, -1 / 2; 0, 1, 0] : Matrix (Fin 3) (Fin 3) D.host.E) = _
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Formalism.UG.cT, transpose_apply, map_apply]
    fin_cases i <;> fin_cases j <;> simp [antiDiagonalSignGramMatrix, Examples₂.sgn, Matrix.diagonal, map_ofNat] <;> norm_num
  perp := Matrix.ext fun i => i.elim0
  rank := rfl
end GlobalTheory.ChiGrid
end


