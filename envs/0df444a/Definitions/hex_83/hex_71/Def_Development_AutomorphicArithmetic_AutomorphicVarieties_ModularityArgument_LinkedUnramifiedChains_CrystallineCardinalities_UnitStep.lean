-- Prove2me | Definitions.hex_83.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_UnitStep
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_UnitStep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:09:47.835262+00:00
-- url     : https://prove2.me/theorems/8371e9ac-57fc-54b2-9749-f77f3656b8f4
-- title:
--   Unit Step
-- statement:
--   Definitions and structural lemmas for Unit Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/UnitStep.lean

import Definitions.hex_79.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PresDefs
import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Z.J
section Gen
variable {D N : Type} [Group D] [TopologicalSpace D] [AddCommGroup N]
def Zc (ρ : Representation ℤ D N) : Set (D → N) := {z | IsLocallyConstant z ∧ ∀ s t, z (s * t) = z s + ρ s (z t)}
def HomMu {D N : Type} [Group D] [AddCommGroup N] (l : ℕ) [Fact l.Prime] (k : ℕ) (ε : D →* ℤ_[l]ˣ) (ρ : Representation ℤ D N) :
    Set (N →+ ZMod (l ^ k)) := {f | ∀ s x, f (ρ s x) = PadicInt.toZModPow k (ε s : ℤ_[l]) * f x}
end Gen
def LE (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] (ε : D →* ℤ_[l]ˣ) (d : ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (N : Type) [AddCommGroup N] [Finite N] (ρ : Representation ℤ D N), (∀ x : N, l ^ k • x = 0) →
    IsOpen (ρ.ker : Set D) → (Zc ρ).Finite ∧ (Zc ρ).ncard = Nat.card N ^ (1 + d) * (HomMu l k ε ρ).ncard
def GenI (l : ℕ) {D : Type} [Group D] [TopologicalSpace D] (I : Subgroup D) (d : ℕ) : Prop :=
  ∃ u : Fin d → D, (∀ a, u a ∈ I) ∧ ∀ (k : ℕ) (A : Type) [AddCommGroup A] [Finite A], (∀ x : A, l ^ k • x = 0) →
    ∀ a : D → A, IsLocallyConstant a → (∀ s t, a (s * t) = a s + a t) → (∀ j, a (u j) = 0) → ∀ g ∈ I, a g = 0
variable {l : ℕ} [Fact l.Prime]
def LocE {κ : Type} [Field κ] (F : Frame l κ) : Prop := ∀ v, LE l (F.Gv v) (F.eps.comp (F.loc v)) (F.dv v)
def ZL {κ : Type} [Field κ] (F : Frame l κ) {N : Type} [AddCommGroup N] (ρ : Representation ℤ F.Γ N)
    (Z : ∀ v, Set (F.Gv v → N)) : Set (F.Γ → N) := {z | z ∈ Zc ρ ∧ ∀ v, (fun s => z (F.loc v s)) ∈ Z v}
def GWL {κ : Type} [Field κ] (F : Frame l κ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (N : Type) [AddCommGroup N] [Finite N] (ρ : Representation ℤ F.Γ N), (∀ x : N, l ^ k • x = 0) →
    IsOpen (ρ.ker : Set F.Γ) → ∀ Z : ∀ v, AddSubgroup (F.Gv v → N), (∀ v, (Z v : Set (F.Gv v → N)) ⊆ Zc (ρ.comp (F.loc v))) →
    (∀ v (Y : N), (fun s => ρ (F.loc v s) Y - Y) ∈ Z v) →
    (ZL F ρ fun v => Z v).Finite ∧
    Nat.card N * ∏ v, Nat.card (Z v) ≤ (ZL F ρ fun v => Z v).ncard * (HomMu l k F.eps ρ).ncard *
      (∏ w, {x : N | ρ (F.cw w) x = x}.ncard) * Nat.card N ^ Fintype.card F.V
section Pt
variable {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
abbrev Ok (l : ℕ) (O : Type) [CommRing O] (k : ℕ) : Type := O ⧸ Ideal.span {(l : O) ^ k}
def UnitStep {D : Type} [Group D] [TopologicalSpace D] (I : Subgroup D) (ε : D →* ℤ_[l]ˣ) (t : D →* GL (Fin 3) O) (i : Fin 2) : Prop :=
  (∀ s, (t s : Matrix (Fin 3) (Fin 3) O) i.castSucc i.castSucc =
    algebraMap ℤ_[l] O (ε s) * (t s : Matrix (Fin 3) (Fin 3) O) i.succ i.succ) ∧
  ∃ u β : D → O, AdicCont (maximalIdeal O) u ∧ AdicCont (maximalIdeal O) β ∧ (∀ s s', u (s * s') = u s + u s') ∧
    (∀ s ∈ I, u s = 0) ∧ (∃ s, u s ≠ 0) ∧ ∀ s s', β (s * s') = β s + algebraMap ℤ_[l] O (ε s) * β s' -
      (t s : Matrix (Fin 3) (Fin 3) O) i.castSucc i.succ * ((t s)⁻¹ : GL (Fin 3) O) i.succ i.succ * u s'
structure TriRep {D : Type} [Group D] [TopologicalSpace D] (t : D →* GL (Fin 3) O) : Prop where
  cont : ∀ i j, AdicCont (maximalIdeal O) fun s => (t s : Matrix (Fin 3) (Fin 3) O) i j
  tri : ∀ s, UpT (t s : Matrix (Fin 3) (Fin 3) O)
  dist : ∃ s, ∀ i j, i ≠ j → IsUnit ((t s : Matrix (Fin 3) (Fin 3) O) i i - (t s : Matrix (Fin 3) (Fin 3) O) j j)
def cj {D : Type} [Group D] (k : ℕ) (t : D →* GL (Fin 3) O) (s : D) (X : Matrix (Fin 3) (Fin 3) (Ok l O k)) :
    Matrix (Fin 3) (Fin 3) (Ok l O k) :=
  (t s : Matrix (Fin 3) (Fin 3) O).map (Ideal.Quotient.mk _) * X * (((t s)⁻¹ : GL (Fin 3) O) : Matrix (Fin 3) (Fin 3) O).map (Ideal.Quotient.mk _)
def ZF {D : Type} [Group D] [TopologicalSpace D] (I : Subgroup D) (k : ℕ) (t : D →* GL (Fin 3) O) :
    Set (D → Matrix (Fin 3) (Fin 3) (Ok l O k)) :=
  {z | IsLocallyConstant z ∧ (∀ s s', z (s * s') = z s + cj k t s (z s')) ∧ (∀ s, UpT (z s)) ∧ ∀ s ∈ I, ∀ i, z s i i = 0}
variable {F : Frame l (ResidueField O)}
def Linked (ρ : NRep F 3 O) (v : F.V) (i : Fin 2) : Prop :=
  ∀ s, (ρ.ψ v i.castSucc s : O) = algebraMap ℤ_[l] O (F.eps (F.loc v s)) * (ρ.ψ v i.succ s : O)
def UnitAt (ρ : NRep F 3 O) (v : F.V) (i : Fin 2) : Prop :=
  ∃ (g : GL (Fin 3) O) (t : F.Gv v →* GL (Fin 3) O),
    (∀ s, (t s : Matrix (Fin 3) (Fin 3) O) = (g : Matrix (Fin 3) (Fin 3) O) * ρ.r (F.loc0 v s) * ((g⁻¹ : GL (Fin 3) O) : Matrix (Fin 3) (Fin 3) O)) ∧
    (∀ s, UpT (t s : Matrix (Fin 3) (Fin 3) O)) ∧ (∀ s j, (t s : Matrix (Fin 3) (Fin 3) O) j j = (ρ.ψ v j s : O)) ∧
    UnitStep (F.Iv v) (F.eps.comp (F.loc v)) t i
def WDer {R : Type} [CommRing R] [Algebra O R] (ρ : NRep F 3 R) (ξ : R →ₐ[O] O) (X : Type) [AddCommGroup X] [Module O X] :
    Set (R →ₗ[O] X) :=
  {δ | (∀ a b, δ (a * b) = ξ a • δ b + ξ b • δ a) ∧ ∀ v j, ∀ s ∈ F.Iv v, δ (ρ.ψ v j s : R) = 0}
def triOf {C : Type} [CommRing C] {κ : Type} [Field κ] {F : Frame l κ} (B : Box F 3 C) (v : F.V) : F.Gv v →* GL (Fin 3) C where
  toFun s := B.g v * (B.r (F.loc v s)).left * (B.g v)⁻¹
  map_one' := by simp
  map_mul' s t := by
    have h : (B.r (F.loc v s)).right = 1 := by rw [B.nu]; exact (F.loc0 v s).2
    rw [map_mul, map_mul, SemidirectProduct.mul_left, h, map_one]
    simp [mul_assoc]
abbrev boxK (B : Box F 3 O) (k : ℕ) : Box F 3 (Ok l O k) := B.map (Ideal.Quotient.mk _)
def adK (B : Box F 3 O) (k : ℕ) : Representation ℤ F.Γ (Matrix (Fin 3) (Fin 3) (Ok l O k)) where
  toFun s := ((boxK B k).ad s).toAddMonoidHom.toIntLinearMap
  map_one' := by ext X : 1; simp
  map_mul' s t := by ext X : 1; simp
def Zv (B : Box F 3 O) (k : ℕ) (v : F.V) : Set (F.Gv v → Matrix (Fin 3) (Fin 3) (Ok l O k)) :=
  {z | ∃ z' ∈ ZF (F.Iv v) k (triOf B v), ∃ Y, ∀ s, z s =
    ((((boxK B k).g v)⁻¹ : GL (Fin 3) (Ok l O k)) : Matrix (Fin 3) (Fin 3) (Ok l O k)) * z' s * ((boxK B k).g v : Matrix (Fin 3) (Fin 3) (Ok l O k)) +
      (adK B k (F.loc v s) Y - Y)}
def ZN (B : Box F 3 O) (k : ℕ) : Set (F.Γ → Matrix (Fin 3) (Fin 3) (Ok l O k)) :=
  {z | z ∈ ZL F (adK B k) (Zv B k) ∧ z F.c = 0 ∧ ∀ i j, i ≠ j →
    (z F.g0 * ((boxK B k).r F.g0).mat - z (F.star F.g0) * ((boxK B k).r (F.star F.g0)).mat) i j = 0}
end Pt
def TAN : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O]
    (F : Frame l (ResidueField O)) (C₀ : ℕ), F.Ok C₀ → (l : O) ≠ 0 → GWL F → LocE F → ∀ (S : Space O F 3) (ξ : S.R →ₐ[O] O)
    (v : F.V) (i : Fin 2), UnitAt (S.ρ.map (ξ : S.R →+* O)) v i →
    ∃ δ ∈ WDer S.ρ ξ O, ∃ δ' ∈ WDer S.ρ ξ O, LinearIndependent O ![δ, δ']
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal in

def CountsOf : Prop :=
  GC.Hypotheses₂ → ∀ (l : ℕ) [Fact l.Prime] (κ : Type) [Field κ] (Φ : Frame l κ) (F Ω : Type) [Field F] [NumberField F] [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω] S K π ι A pl e c, GC.FLink (F := F) (Ω := Ω) l Φ S K π ι A pl e c → GWL Φ ∧ LocE Φ
end UpperTheory.V.Z.J
end


