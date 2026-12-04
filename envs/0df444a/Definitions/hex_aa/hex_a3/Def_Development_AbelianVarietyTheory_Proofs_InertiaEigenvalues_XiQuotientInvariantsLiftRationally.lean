-- Prove2me | Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T13:58:59.68764+00:00
-- url     : https://prove2.me/theorems/aaa3d79a-9397-5f3d-ab9e-b2173edde5b4
-- title:
--   Xi Quotient Invariants Lift Rationally
-- statement:
--   Definitions and structural lemmas for Xi Quotient Invariants Lift Rationally, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiQuotientInvariantsLiftRationally.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
namespace GlobalTheory.InvariantLift
open TensorProduct Module
section Coord
variable {R T M ι : Type} [CommRing R] [AddCommGroup T] [Module R T] [AddCommGroup M] [Module R M]
  [Fintype ι] (b : Basis ι R T)
def co (k : ι) : T ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap ∘ₗ LinearMap.rTensor M (b.coord k)
end Coord
section Abstract
variable {R F T V B M : Type} [CommRing R] [Field F] [Algebra R F] [AddCommGroup T] [Module R T]
  [AddCommGroup V] [Module F V] [AddCommGroup B] [Module F B] [AddCommGroup M] [Module R M]
def Phi (i : T →+ V) (hi : ∀ (c : R) t, i (c • t) = algebraMap R F c • i t) (β : M →+ B)
    (hβ : ∀ (c : R) m, β (c • m) = algebraMap R F c • β m) : T ⊗[R] M →+ V ⊗[F] B :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (fun m => i t ⊗ₜ[F] β m)
      (fun m m' => by rw [map_add, tmul_add]))
      (fun t t' => by ext m; simp [add_tmul]))
    (fun c t m => by simp [hi, hβ, smul_tmul])
end Abstract
section Period
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
def iD : Ainf l →+* P.R.BdR := (P.ιB : P.R.B →+* P.R.BdR).comp AI.ιA
theorem inclW_inj : Function.Injective (inclW l) :=
  WittVector.map_injective _ (IsFractionRing.injective (OCb l) (Cb l))
def eM (a : ℤ) : Ainf l →ₗ[ℤ_[l]] ↥(Mxi (AinfSub l) (xiU AI) a) :=
  LinearMap.codRestrict _
    ((LinearMap.mulLeft ℤ_[l] (((xiU AI) ^ a : (WCb l)ˣ) : WCb l)) ∘ₗ (inclWA l).toLinearMap)
    (fun y => ⟨inclWA l y, ⟨y, rfl⟩, rfl⟩)
theorem eM_coe (a : ℤ) (y : Ainf l) :
    (eM AI a y : WCb l) = (((xiU AI) ^ a : (WCb l)ˣ) : WCb l) * inclW l y := rfl
theorem eM_bij (a : ℤ) : Function.Bijective (eM AI a) := by
  constructor
  · intro y y' h
    have h1 := congrArg (fun m : ↥(Mxi (AinfSub l) (xiU AI) a) => (m : WCb l)) h
    simp only [eM_coe] at h1
    exact inclW_inj ((Units.isUnit _).mul_left_cancel h1)
  · rintro ⟨x, y, ⟨y', rfl⟩, rfl⟩
    exact ⟨y', rfl⟩
def eE (a : ℤ) : Ainf l ≃ₗ[ℤ_[l]] ↥(Mxi (AinfSub l) (xiU AI) a) :=
  LinearEquiv.ofBijective (eM AI a) (eM_bij AI a)
variable (u : (P.R.BdR)ˣ)
def beta (a : ℤ) : ↥(Mxi (AinfSub l) (xiU AI) a) →+ P.R.BdR :=
  (AddMonoidHom.mulLeft ((u ^ a : (P.R.BdR)ˣ) : P.R.BdR)).comp
    ((iD AI).toAddMonoidHom.comp (eE AI a).symm.toLinearMap.toAddMonoidHom)
variable (hu : (u : P.R.BdR) = iD AI AI.ξ)
include hu
end Period
section Bases
end Bases
section Generic
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.N
variable {R F LL O G : Type} [CommRing R] [Field F] [Field LL] [CommRing O] [Algebra R F]
  [Algebra F LL] [Algebra O LL] [Algebra R O] [TopologicalSpace LL] [Group G] [TopologicalSpace G]
theorem modTop_trans [TopologicalSpace F] [IsTopologicalRing LL] [IsModuleTopology F LL] (V : Type)
    [AddCommGroup V] [Module LL V] [Module F V] [IsScalarTower F LL V] [FiniteDimensional LL V]
    [TopologicalSpace V] [IsModuleTopology LL V] : IsModuleTopology F V := by
  haveI : ContinuousAdd V := IsModuleTopology.toContinuousAdd LL V
  let e := (Module.finBasis LL V).equivFun
  let e' : (Fin (finrank LL V) → LL) ≃L[F] V :=
    { e.symm.restrictScalars F with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap }
  exact IsModuleTopology.iso e'
def resRep (R : Type) [CommRing R] [Algebra R F] [TopologicalSpace F] [IsTopologicalRing LL]
    [IsModuleTopology F LL] [FiniteDimensional F LL] {H : Type} [Group H] [TopologicalSpace H]
    (f : H →* G) (hf : Continuous f) (T : LocLat G F LL O) : GRep H F F R where
  V := T.V
  modLL := T.modQp
  modQp := T.modQp
  modO := Module.compHom T.V (algebraMap R F)
  towO := letI : Module R T.V := Module.compHom T.V (algebraMap R F)
    ⟨fun c x v => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  fd := Module.Finite.trans LL T.V
  mtop := modTop_trans (LL := LL) T.V
  csmul := ⟨fun c => by
    simpa only [algebraMap_smul] using continuous_const_smul (T := T.V) (algebraMap F LL c)⟩
  ρ :=
    { toFun := fun g => (T.ρ (f g)).restrictScalars F
      map_one' := by rw [map_one, map_one]; rfl
      map_mul' := fun g h => by rw [map_mul, map_mul]; rfl }
  cont := fun x => (T.cont x).comp hf
end Generic
section Lattice
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]
theorem finKs (K : FinExt l) (s : ℕ) : FiniteDimensional ℚ_[l] ↥(Ks K s) := by
  classical
  haveI := K.2
  haveI : FiniteDimensional ℚ_[l] ↥(K0 K) := FiniteDimensional.of_injective
    (IntermediateField.inclusion (inf_le_left : K0 K ≤ K.1)).toLinearMap
    (IntermediateField.inclusion_injective (inf_le_left : K0 K ≤ K.1))
  have hpos : 0 < l ^ s := pow_pos (Fact.out : l.Prime).pos s
  haveI : Finite {x : Om l | x ^ (l ^ s) = 1} := by
    refine Set.Finite.to_subtype (Set.Finite.subset
      (Polynomial.nthRoots (l ^ s) (1 : Om l)).toFinset.finite_toSet ?_)
    intro x hx
    simpa [Polynomial.mem_nthRoots hpos] using hx
  haveI : FiniteDimensional ℚ_[l]
      ↥(IntermediateField.adjoin ℚ_[l] {x : Om l | x ^ (l ^ s) = 1}) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact IntermediateField.finiteDimensional_sup _ _
def lev (K : FinExt l) (j : ℕ) : FinExt l := ⟨Ks K j, finKs K j⟩
end Lattice
section Crys
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
variable {R F LL O G H : Type} [CommRing R] [Field F] [Field LL] [CommRing O] [Algebra R F]
  [Algebra F LL] [Algebra O LL] [TopologicalSpace LL] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [TopologicalSpace F] [IsTopologicalRing LL]
  [IsModuleTopology F LL] [FiniteDimensional F LL]
  {K₀ K K₀' K' : Type} [Field K₀] [Field K] [Field K₀'] [Field K']
  [Algebra F K₀] [Algebra F K] [Algebra K₀ K] [IsScalarTower F K₀ K]
  [Algebra F K₀'] [Algebra F K'] [Algebra K₀' K'] [IsScalarTower F K₀' K']
  {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra F B] [Algebra F BdR]
  [Algebra K₀ B] [IsScalarTower F K₀ B] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower F K BdR]
  [IsScalarTower K₀ K BdR] [IsScalarTower F K₀ BdR]
  [Algebra K₀' B] [IsScalarTower F K₀' B] [Algebra K₀' BdR] [Algebra K' BdR] [IsScalarTower F K' BdR]
  [IsScalarTower K₀' K' BdR] [IsScalarTower F K₀' BdR]
end Crys
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
end GlobalTheory.InvariantLift


