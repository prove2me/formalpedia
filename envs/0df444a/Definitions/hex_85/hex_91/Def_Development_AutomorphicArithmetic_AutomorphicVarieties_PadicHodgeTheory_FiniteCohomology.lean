-- Prove2me | Definitions.hex_85.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteCohomology
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteCohomology
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:33:06.759117+00:00
-- url     : https://prove2.me/theorems/85911a14-ee24-5677-9051-8f8a57d78f99
-- title:
--   Finite Cohomology
-- statement:
--   Definitions and structural lemmas for Finite Cohomology, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/FiniteCohomology.lean

import Mathlib
import Definitions.hex_b5.hex_47.Def_ReciprocityTheory_GaloisValuations_ContinuousConstSMulQuotient
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_95.hex_95.Thm_GlobalTheory_MemLoc_exists_locPrime_tied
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


set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Loc
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module
section Groups
variable (v : ℕ) [Fact v.Prime]
def Iq : Subgroup (GQ v) := (MaximalUnramifiedExtension v).fixingSubgroup
variable {v} in

def IsFrob (σ : GQ v) : Prop := ∀ x : Om v, ‖x‖ ≤ 1 → ‖σ x - x ^ v‖ < 1
def cyc (l : ℕ) [Fact l.Prime] : GQ v →* ℤ_[l]ˣ :=
  (cyclotomicCharacter (Om v) l).comp (MulSemiringAction.toRingAut (GQ v) (Om v))
def cycA (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [Algebra ℤ_[l] A] : GQ v →* Aˣ :=
  (Units.map (algebraMap ℤ_[l] A : ℤ_[l] →* A)).comp (cyc v l)
def botExt : FinExt v := ⟨⊥, inferInstance⟩
variable {v}
def incl {K K' : FinExt v} (h : K.1 ≤ K'.1) : ↥(GK K') →* ↥(GK K) :=
  Subgroup.inclusion fun _ hg x => hg ⟨x.1, h x.2⟩
def HasWeight {G A : Type} [Group G] [TopologicalSpace G] [CommRing A] [Algebra ℤ_[v] A]
    (φ : G →* GQ v) (κ : G →* Aˣ) (w : ℤ) : Prop :=
  ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ g ∈ U, φ g ∈ Iq v → κ g = cycA v v A (φ g) ^ w
end Groups
section Rep
variable {G A : Type} [Group G] [CommRing A]
def chRep (κ : G →* Aˣ) : Representation A G A where
  toFun g := ((κ g : Aˣ) : A) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]
def colRep {n : Type} [Fintype n] [DecidableEq n] (r : G →* GL n A) : Representation A G (n → A) where
  toFun g := Matrix.toLin' (r g : Matrix n n A)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by simp [Module.End.mul_eq_comp]
def adGL {n : Type} [Fintype n] [DecidableEq n] (r : G →* GL n A) : Representation A G (Matrix n n A) where
  toFun g :=
    { toFun := fun X => (r g : Matrix n n A) * X * ((r g)⁻¹ : GL n A)
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a X => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  map_one' := by ext1 X; simp
  map_mul' g h := by
    ext1 X
    simp only [map_mul, Units.val_mul, mul_inv_rev, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply,
      Matrix.mul_assoc]
def resCoef (Q : Type) [CommRing Q] [Algebra Q A] {V : Type} [AddCommGroup V] [Module A V] [Module Q V]
    [IsScalarTower Q A V] (ρ : Representation A G V) : Representation Q G V where
  toFun g := (ρ g).restrictScalars Q
  map_one' := by ext; simp
  map_mul' g h := by ext; simp
end Rep
section Period
variable (l : ℕ) [Fact l.Prime]
def PP : LocPrime l := (GlobalTheory.MemLoc.exists_locPrime_tied l).choose
def AIP : LocAinf l (PP l) := (GlobalTheory.MemLoc.exists_locPrime_tied l).choose_spec.choose
abbrev Bcr : Type := (PP l).R.B
abbrev Bdr : Type := (PP l).R.BdR
variable {l}
variable {G A V : Type} [Group G] [CommRing A] [Algebra ℚ_[l] A] [AddCommGroup V] [Module A V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] A V] (φ : G →* GQ l) (ρ : Representation A G V)
def actC (g : G) : V ⊗[ℚ_[l]] Bcr l →ₗ[A] V ⊗[ℚ_[l]] Bcr l :=
  AlgebraTensorModule.map (ρ g) ((PP l).actQ (φ g)).toLinearMap
def actD (g : G) : V ⊗[ℚ_[l]] Bdr l →ₗ[A] V ⊗[ℚ_[l]] Bdr l :=
  AlgebraTensorModule.map (ρ g) ((PP l).actQdR (φ g)).toLinearMap
def Dcr : Submodule A (V ⊗[ℚ_[l]] Bcr l) := ⨅ g : G, LinearMap.ker (actC φ ρ g - LinearMap.id)
def Ddr : Submodule A (V ⊗[ℚ_[l]] Bdr l) := ⨅ g : G, LinearMap.ker (actD φ ρ g - LinearMap.id)
variable (A V) in

def FilT (a : ℤ) : Submodule A (V ⊗[ℚ_[l]] Bdr l) :=
  LinearMap.range (AlgebraTensorModule.map (LinearMap.id : V →ₗ[A] V)
    ((((PP l).PD (botExt l)).Fil a).restrictScalars ℚ_[l]).subtype)
def FilD (a : ℤ) : Submodule A (V ⊗[ℚ_[l]] Bdr l) := Ddr φ ρ ⊓ FilT A V a
def finiteCocycles [TopologicalSpace G] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul A V] :
    Submodule A (G → V) where
  carrier := {c | c ∈ Z1 ρ ∧ ∃ x : V ⊗[ℚ_[l]] Bcr l, ∀ g, c g ⊗ₜ[ℚ_[l]] (1 : Bcr l) = actC φ ρ g x - x}
  zero_mem' := ⟨(Z1 ρ).zero_mem, 0, fun g => by simp⟩
  add_mem' := by
    rintro a b ⟨ha, x, hx⟩ ⟨hb, y, hy⟩
    refine ⟨(Z1 ρ).add_mem ha hb, x + y, fun g => ?_⟩
    simp only [Pi.add_apply, add_tmul, hx, hy, map_add]
    abel
  smul_mem' := by
    rintro c a ⟨ha, x, hx⟩
    refine ⟨(Z1 ρ).smul_mem c ha, c • x, fun g => ?_⟩
    simp only [Pi.smul_apply, map_smul, ← smul_sub, ← hx]
    rfl
def finiteCohomology [TopologicalSpace G] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul A V] :
    Submodule A (H1 ρ) :=
  ((finiteCocycles φ ρ).comap (Z1 ρ).subtype).map (Submodule.mkQ _)
end Period
section admitted
variable {l : ℕ} [Fact l.Prime] {A V : Type} [CommRing A] [Algebra ℚ_[l] A] [AddCommGroup V] [Module A V]
  [Module ℚ_[l] V] [IsScalarTower ℚ_[l] A V]
def Crys (K : FinExt l) (ρ : Representation A ↥(GK K) V) : Prop := IsCrys ((PP l).PD K) (resCoef ℚ_[l] ρ)
def DeRham (K : FinExt l) (ρ : Representation A ↥(GK K) V) : Prop := IsDR ((PP l).PD K) (resCoef ℚ_[l] ρ)
def Semist (K : FinExt l) (ρ : Representation A ↥(GK K) V) : Prop := GlobalTheory.Pst.IsSst (PP l) (resCoef ℚ_[l] ρ)
variable (V) in

def smulD (K : FinExt l) : A ⊗[ℚ_[l]] ↥K.1 →ₗ[ℚ_[l]] Module.End ℚ_[l] (V ⊗[ℚ_[l]] Bdr l) :=
  (TensorProduct.homTensorHomMap (RingHom.id ℚ_[l]) V (Bdr l) V (Bdr l)).comp
    (TensorProduct.map (Algebra.lsmul ℚ_[l] ℚ_[l] V : A →ₐ[ℚ_[l]] Module.End ℚ_[l] V).toLinearMap
      (Algebra.lsmul ℚ_[l] ℚ_[l] (Bdr l) : ↥K.1 →ₐ[ℚ_[l]] Module.End ℚ_[l] (Bdr l)).toLinearMap)
variable (V) in

def smulC (K : FinExt l) : A ⊗[ℚ_[l]] ↥(K0 K) →ₗ[ℚ_[l]] Module.End ℚ_[l] (V ⊗[ℚ_[l]] Bcr l) :=
  (TensorProduct.homTensorHomMap (RingHom.id ℚ_[l]) V (Bcr l) V (Bcr l)).comp
    (TensorProduct.map (Algebra.lsmul ℚ_[l] ℚ_[l] V : A →ₐ[ℚ_[l]] Module.End ℚ_[l] V).toLinearMap
      (Algebra.lsmul ℚ_[l] ℚ_[l] (Bcr l) : ↥(K0 K) →ₐ[ℚ_[l]] Module.End ℚ_[l] (Bcr l)).toLinearMap)
def HodgeType (K : FinExt l) (ρ : Representation A ↥(GK K) V) (m : ℤ → ℕ) : Prop :=
  ∀ i : ℤ, ∃ x : Fin (m i) → V ⊗[ℚ_[l]] Bdr l, (∀ a, x a ∈ FilD (GK K).subtype ρ i) ∧
    ∀ y ∈ FilD (GK K).subtype ρ i, ∃! c : Fin (m i) → A ⊗[ℚ_[l]] ↥K.1,
      y - ∑ a, smulD V K (c a) (x a) ∈ FilD (GK K).subtype ρ (i + 1)
def CrysTypeOver (K L : FinExt l) (h : K.1 ≤ L.1) (ρ : Representation A ↥(GK K) V) (n : ℕ)
    (t : ↥(GK K) → A) : Prop :=
  ((GK L).subgroupOf (GK K)).Normal ∧ Crys L (ρ.comp (incl h)) ∧
  ∃ x : Fin n → V ⊗[ℚ_[l]] Bcr l, (∀ a, x a ∈ Dcr (GK L).subtype (ρ.comp (incl h))) ∧
    (∀ y ∈ Dcr (GK L).subtype (ρ.comp (incl h)), ∃! c : Fin n → A ⊗[ℚ_[l]] ↥(K0 L),
      y = ∑ a, smulC V L (c a) (x a)) ∧
    ∀ γ : ↥(GK K), (γ : GQ l) ∈ Iq l → ∀ M : Matrix (Fin n) (Fin n) (A ⊗[ℚ_[l]] ↥(K0 L)),
      (∀ b, actC (GK K).subtype ρ γ (x b) = ∑ a, smulC V L (M a b) (x a)) → M.trace = t γ ⊗ₜ[ℚ_[l]] 1
def PotCrysType (K : FinExt l) (ρ : Representation A ↥(GK K) V) (n : ℕ) (m : ℤ → ℕ) (t : ↥(GK K) → A) : Prop :=
  HodgeType K ρ m ∧ ∃ (L : FinExt l) (h : K.1 ≤ L.1), CrysTypeOver K L h ρ n t
end admitted
end UpperTheory.V.Loc


