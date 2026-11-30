-- Prove2me | Definitions.hex_47.hex_00.Def_Formalism_AdmissibleDesigns_TensSubsingleton
-- name    : Formalism_AdmissibleDesigns_TensSubsingleton
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T18:11:11.067318+00:00
-- url     : https://prove2.me/theorems/4700ecf6-d412-591f-8bb4-2efcfdc8f2dc
-- title:
--   Tens Subsingleton
-- statement:
--   Definitions and structural lemmas for Tens Subsingleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TensSubsingleton.lean

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Classical
namespace Formalism.MainNotions.N.K.TBa
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N TensorProduct
section Crys
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [Algebra O LL]
section Fil
variable {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
  (ρ : Representation LL G V)
variable [FiniteDimensional LL ↥(DdR PD ρ)]
end Fil
section Sums
variable {ι : Type} {k : ℕ} (Ms : ι → G →* Matrix (Fin k) (Fin k) LL)
def sumRep {m : ℕ} (xs : Fin m → ι) : Representation LL G (Fin m → Fin k → LL) where
  toFun g :=
    { toFun := fun s a => (Ms (xs a) g).mulVec (s a)
      map_add' := fun s t => funext fun a => Matrix.mulVec_add _ _ _
      map_smul' := fun c s => funext fun a => by simp [Matrix.mulVec_smul] }
  map_one' := LinearMap.ext fun s => funext fun a => by simp
  map_mul' g h := LinearMap.ext fun s => funext fun a => by simp [Matrix.mulVec_mulVec]
variable (hMc : ∀ x, Continuous (Ms x))
include hMc
theorem cont_mulVec (x : ι) (v : Fin k → LL) : Continuous fun g => (Ms x g).mulVec v := by
  exact (hMc x).matrix_mulVec continuous_const
def sumG {m : ℕ} (xs : Fin m → ι) : GRep G Qp LL O where
  V := Fin m → Fin k → LL
  ρ := sumRep Ms xs
  cont s := continuous_pi fun a => cont_mulVec Ms hMc (xs a) (s a)
def matG (x : ι) : GRep G Qp LL O where
  V := Fin k → LL
  ρ := matRep (Ms x)
  cont v := cont_mulVec Ms hMc x v
end Sums
section Quot
def quotRep {V : Type} [AddCommGroup V] [Module LL V] (ρ : Representation LL G V) (U : Submodule LL V)
    (hU : ∀ g, ∀ u ∈ U, ρ g u ∈ U) : Representation LL G (V ⧸ U) where
  toFun g := U.mapQ U (ρ g) (fun u hu => hU g u hu)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | H v => simp
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | H v => simp
def QV (A : GRep G Qp LL O) (U : Submodule LL A.V) : Type := A.V ⧸ U
variable (A : GRep G Qp LL O) (U : Submodule LL A.V)
instance : AddCommGroup (QV A U) := inferInstanceAs (AddCommGroup (A.V ⧸ U))
instance : Module LL (QV A U) := inferInstanceAs (Module LL (A.V ⧸ U))
instance : Module Qp (QV A U) := inferInstanceAs (Module Qp (A.V ⧸ U))
instance instQVtowQp : IsScalarTower Qp LL (QV A U) := ⟨fun a b x => by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    change (a • b) • (Submodule.Quotient.mk v : A.V ⧸ U) = a • (b • (Submodule.Quotient.mk v : A.V ⧸ U))
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_assoc]⟩
instance : Module O (QV A U) := inferInstanceAs (Module O (A.V ⧸ U))
instance instQVtowO : IsScalarTower O LL (QV A U) := ⟨fun a b x => by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    change (a • b) • (Submodule.Quotient.mk v : A.V ⧸ U) = a • (b • (Submodule.Quotient.mk v : A.V ⧸ U))
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_assoc]⟩
instance : FiniteDimensional LL (QV A U) := inferInstanceAs (FiniteDimensional LL (A.V ⧸ U))
instance : TopologicalSpace (QV A U) := moduleTopology LL (QV A U)
instance : IsModuleTopology LL (QV A U) := ⟨rfl⟩
instance : ContinuousAdd (QV A U) := IsModuleTopology.toContinuousAdd LL (QV A U)
instance : ContinuousSMul LL (QV A U) := IsModuleTopology.toContinuousSMul LL (QV A U)
def qmk : A.V →ₗ[LL] QV A U := U.mkQ
def quotG (hU : ∀ g, ∀ u ∈ U, A.ρ g u ∈ U) : GRep G Qp LL O where
  V := QV A U
  towQp := instQVtowQp A U
  towO := instQVtowO A U
  ρ := quotRep A.ρ U hU
  cont x := by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      have hq : Continuous (qmk A U) := IsModuleTopology.continuous_of_linearMap (qmk A U)
      exact hq.comp (A.cont v)
end Quot
section Cons
variable {W : Type} [AddCommGroup W] [Module LL W]
def consZ (m : ℕ) : (Fin m → W) →ₗ[LL] (Fin (m + 1) → W) where
  toFun s := Fin.cons 0 s
  map_add' s t := funext fun a => Fin.cases (by simp) (fun j => by simp) a
  map_smul' c s := funext fun a => Fin.cases (by simp) (fun j => by simp) a
def consV (m : ℕ) : W →ₗ[LL] (Fin (m + 1) → W) where
  toFun v := Fin.cons v 0
  map_add' s t := funext fun a => Fin.cases (by simp) (fun j => by simp) a
  map_smul' c s := funext fun a => Fin.cases (by simp) (fun j => by simp) a
end Cons
section Main
variable {ι : Type} {k : ℕ} (Ms : ι → G →* Matrix (Fin k) (Fin k) LL)
  (hF : TruncatedSeriesCountingIdentities.FontaineAt PD LL O)
variable (hMc : ∀ x, Continuous (Ms x)) (hMs : ∀ x, IsCrys PD (matRep (Ms x)))
include hF hMc hMs
end Main
end Crys
end Formalism.MainNotions.N.K.TBa
end


