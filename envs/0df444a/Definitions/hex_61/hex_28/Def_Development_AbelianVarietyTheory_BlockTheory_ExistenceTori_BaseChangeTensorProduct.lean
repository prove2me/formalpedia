-- Prove2me | Definitions.hex_61.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BaseChangeTensorProduct
-- name    : Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BaseChangeTensorProduct
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T21:26:29.395703+00:00
-- url     : https://prove2.me/theorems/61286966-20f7-5c24-ae6f-b934bb9d66f2
-- title:
--   Base Change Tensor Product
-- statement:
--   Definitions and structural lemmas for Base Change Tensor Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/BaseChangeTensorProduct.lean

import Mathlib
import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_a9.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanSteps
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeTensorProduct
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.PullbackSections
open scoped TensorProduct
section BaseChange
variable {K L : Type} [Field K] [Field L] [Algebra K L] {σ : K →+* ℂ} {σ' : L →+* ℂ}
  {C W : Type} [AddCommGroup C] [Module K C] [AddCommGroup W] [Module ℂ W]
def bcBil (σ' : L →+* ℂ) (f : C →ₛₗ[σ] W) : L →+ C →+ W where
  toFun t := (DistribSMul.toAddMonoidHom W (σ' t)).comp f.toAddMonoidHom
  map_zero' := by ext F : 1; simp
  map_add' s t := by ext F : 1; simp [add_smul]
theorem bcBil_apply (σ' : L →+* ℂ) (f : C →ₛₗ[σ] W) (t : L) (x : C) : bcBil σ' f t x = σ' t • f x := rfl
def bcAdd (hσ : ∀ a, σ' (algebraMap K L a) = σ a) (f : C →ₛₗ[σ] W) : L ⊗[K] C →+ W :=
  TensorProduct.liftAddHom (bcBil σ' f) fun a t x => by
    rw [bcBil_apply, bcBil_apply, LinearMap.map_smulₛₗ, Algebra.smul_def a t, map_mul, hσ a, smul_smul, mul_comm]
theorem bcAdd_tmul (hσ : ∀ a, σ' (algebraMap K L a) = σ a) (f : C →ₛₗ[σ] W) (t : L) (x : C) :
    bcAdd hσ f (t ⊗ₜ x) = σ' t • f x := rfl
def bcMap (hσ : ∀ a, σ' (algebraMap K L a) = σ a) (f : C →ₛₗ[σ] W) : L ⊗[K] C →ₛₗ[σ'] W where
  toFun := bcAdd hσ f
  map_add' := map_add _
  map_smul' s x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t F => rw [TensorProduct.smul_tmul', bcAdd_tmul, bcAdd_tmul, smul_eq_mul, map_mul, mul_smul]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
end BaseChange
variable {D : D7}
section Forms
variable (T : Core D) (j : ℕ)
abbrev Cf (w : WeightFamilies.Wt D j) : Type := cutR T.C j w
instance instAddCommGroupCf (w : WeightFamilies.Wt D j) : AddCommGroup (Cf T j w) := Submodule.addCommGroup _
instance instModuleCf (w : WeightFamilies.Wt D j) : Module T.Q.c.F (Cf T j w) := Submodule.module _
abbrev la (w : WeightFamilies.Wt D j) : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (T.X₀ j k).Ψ D.R.r := laU (T.U j T.σ₀) (wtA w) w.n
def rd (w : WeightFamilies.Wt D j) : Cf T j w →ₛₗ[T.σ₀] FDSec (T.X₀ j) :=
  (rdU (T.U j T.σ₀)).comp (cutR T.C j w).subtype
def RdCusp (w : WeightFamilies.Wt D j) : Prop :=
  ∀ (F : Cf T j w) k, rd T j w F k ∈ (T.X₀ j k).SS (la T j w k)
def RdIndep (w : WeightFamilies.Wt D j) : Prop := IndepToC (rd T j w)
end Forms
section Generic
variable (T : Core D) (j N : ℕ)
abbrev KT : Type := FractionRing (MvPolynomial (Gaps.EtaleWeightGaps.Idx D j N) T.Q.c.F)
def tv (p : Gaps.EtaleWeightGaps.Idx D j N) : KT T j N :=
  algebraMap (MvPolynomial (Gaps.EtaleWeightGaps.Idx D j N) T.Q.c.F) (KT T j N) (MvPolynomial.X p)
variable {T j N}
def IsExt (σ' : KT T j N →+* ℂ) : Prop := ∀ a : T.Q.c.F, σ' (algebraMap T.Q.c.F (KT T j N) a) = T.σ₀ a
variable (T j N) in

def ExtExists : Prop := ∃ σ' : KT T j N →+* ℂ, IsExt σ'
variable (T j N) in

abbrev CfT (w : WeightFamilies.Wt D j) : Type := KT T j N ⊗[T.Q.c.F] Cf T j w
instance instModuleCfT (w : WeightFamilies.Wt D j) : Module (KT T j N) (CfT T j N w) := TensorProduct.leftModule
def rdGen {σ' : KT T j N →+* ℂ} (hσ : IsExt σ') (w : WeightFamilies.Wt D j) : CfT T j N w →ₛₗ[σ'] FDSec (T.X₀ j) :=
  bcMap hσ (rd T j w)
theorem rdGen_tmul {σ' : KT T j N →+* ℂ} (hσ : IsExt σ') (w : WeightFamilies.Wt D j) (t : KT T j N) (F : Cf T j w) :
    rdGen hσ w (t ⊗ₜ F) = σ' t • rd T j w F := rfl
def genSec {wL : WeightFamilies.Wt D j} (w : Fin N → Cf T j wL) (i : Fin (WeightFamilies.dimY D j + 1)) : CfT T j N wL :=
  ∑ k, tv T j N (i, k) ⊗ₜ w k
def rdSec (σ' : KT T j N →+* ℂ) {wL : WeightFamilies.Wt D j} (w : Fin N → Cf T j wL) (i : Fin (WeightFamilies.dimY D j + 1)) :
    FDSec (T.X₀ j) :=
  ∑ k, σ' (tv T j N (i, k)) • rd T j wL (w k)
def GenRd {σ' : KT T j N →+* ℂ} (hσ : IsExt σ') (w : WeightFamilies.Wt D j) : Prop :=
  (∀ (x : CfT T j N w) k, rdGen hσ w x k ∈ (T.X₀ j k).SS (la T j w k)) ∧ IndepToC (rdGen hσ w)
end Generic
section Cusps
variable (T : Core D) (j : ℕ)
def Deep (w : WeightFamilies.Wt D j) (c : ℝ) (P : FDSec (T.X₀ j)) : Prop :=
  ∀ k ξ, (T.X₀ j k).IsIso ξ → ∀ ν : (T.X₀ j k).Ψ → ℝ, ∑ τ, ν τ ≤ c →
    ∀ x ∈ (T.X₀ j k).dom, (T.X₀ j k).fj (la T j w k) ξ ν (P k) x = 0
def DualIsLat : Prop :=
  ∀ (cu : T.Cu j) (v : Fin (WeightFamilies.rho D j) → D.host.E),
    v ∈ WeightFamilies.dualZ D (T.Xc j cu) ↔ ∑ i, v i • cu.1.2.e i ∈ (T.X₀ j cu.1.1).Λ
def CoefZero (cu : T.Cu j) (χ : Matrix (Fin (WeightFamilies.rho D j)) (Fin (WeightFamilies.rho D j)) D.host.E)
    (P : FDSec (T.X₀ j)) : Prop :=
  ∀ x ∈ (T.X₀ j cu.1.1).dom,
    FJ.coefFn (FJ.zAct (T.X₀ j cu.1.1) cu.1.2) (FJ.phZ (T.X₀ j cu.1.1) cu.1.2 χ) (P cu.1.1) x = 0
def MaxCuspsC (w : WeightFamilies.Wt D j) (c : ℝ) : Prop :=
  ∀ P : FDSec (T.X₀ j), IsHolCusp (T.X₀ j) (la T j w) P →
    (Deep T j w c P ↔ ∀ (cu : T.Cu j) (χ : WeightFamilies.ExpoSet D (T.Xc j cu)),
      (∃ v : Fin (WeightFamilies.rho D j) → D.host.E, v ≠ 0 ∧ ∑ i, v i • cu.1.2.e i ∈ (T.X₀ j cu.1.1).Λ ∧
        WeightFamilies.trF D (WeightFamilies.hform D χ.1 v v) ≤ c) → CoefZero T j cu χ.1 P) ∧
    ((∀ k, ∀ x ∈ (T.X₀ j k).dom, P k x = 0) ↔
      ∀ (cu : T.Cu j) (χ : WeightFamilies.ExpoSet D (T.Xc j cu)), CoefZero T j cu χ.1 P)
variable {T} (h : LawsCore T)
def DeepIff (CR Tn c : ℝ) (ka : WeightFamilies.Wt D j) : Prop :=
  ∀ F : Cf T j ka, F ∈ WeightFamilies.MggK (recB h) CR Tn c j ka ↔ Deep T j ka (WeightFamilies.c1 D CR Tn c j) (rd T j ka F)
def DeepDescends (CR Tn c : ℝ) (ka : WeightFamilies.Wt D j) : Prop :=
  ∀ P ∈ Submodule.span ℂ (Set.range (rd T j ka)), Deep T j ka (WeightFamilies.c1 D CR Tn c j) P →
    P ∈ Submodule.span ℂ (rd T j ka '' {F : Cf T j ka | F ∈ WeightFamilies.MggK (recB h) CR Tn c j ka})
def TieReadAt : Prop :=
  (∀ w, RdCusp T j w ∧ RdIndep T j w) ∧
  (∀ N, ExtExists T j N ∧ ∀ (σ' : KT T j N →+* ℂ) (hσ : IsExt σ') w, GenRd hσ w) ∧
  ∀ CR Tn c ka, DeepIff j h CR Tn c ka
end Cusps
def TieRead : Prop :=
  ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ), InR D j → TieReadAt j h.toLawsCore
def MaxCusps : Prop :=
  ∀ (D : D7) (T : Top D), LawsP T → ∀ j, InR D j → DualIsLat T.toCore j ∧ ∀ w c, MaxCuspsC T.toCore j w c
example (T : Core D) (j : ℕ) (w : WeightFamilies.Wt D j) (c : ℝ) (P : FDSec (T.X₀ j)) (hP : IsHolCusp (T.X₀ j) (la T j w) P) :
    Deep T j w c P ↔ ∀ k, P k ∈ (T.X₀ j k).SSgt (la T j w k) c :=
  ⟨fun hd k => ⟨hP k, hd k⟩, fun hd k => (hd k).2⟩
example (T : Core D) (j N : ℕ) {σ' : KT T j N →+* ℂ} (hσ : IsExt σ') (w : WeightFamilies.Wt D j) (F : Cf T j w) :
    rdGen hσ w (1 ⊗ₜ F) = rd T j w F := by
  rw [rdGen_tmul, map_one, one_smul]
end GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeTensorProduct


