-- Prove2me | Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:24:01.977707+00:00
-- url     : https://prove2.me/theorems/d36abd2b-c063-4e76-b9df-326e0b331e27
-- title:
--   Finite Classes Subset Admissible Of Good O
-- statement:
--   Definitions and structural lemmas for Finite Classes Subset Admissible Of Good O, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesSubsetAdmissibleOfGoodO.lean

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_77.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfSmulEqZero
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv
import Theorems.hex_e5.hex_86.Thm_GlobalTheory_AdmLoc_SameSS_of_equiv
import Theorems.hex_f4.hex_25.Thm_GlobalTheory_AdmLoc_SameSS_prod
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open scoped Pointwise
namespace GlobalTheory.FiniteAdm
section Alg
variable {O G : Type} [CommRing O] [Group G]
def lastEquiv (O A B : Type) [CommRing O] [AddCommGroup A] [Module O A] [AddCommGroup B] [Module O B] (s : ℕ) :
    (A × (Fin (s + 1) → B)) ≃ₗ[O] ((A × (Fin s → B)) × B) where
  toFun x := ((x.1, fun i => x.2 i.castSucc), x.2 (Fin.last s))
  invFun y := (y.1.1, Fin.snoc (α := fun _ => B) y.1.2 y.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Prod.ext rfl (Fin.snoc_init_self x.2)
  right_inv y := by simp
end Alg
section Top
variable {LL O V : Type} [Field LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL]
  [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] [TopologicalSpace V] [IsModuleTopology LL V]
end Top
section Lat
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL]
  [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL]
def extEquiv {V : Type} [AddCommGroup V] [Module O V] (hinj : Function.Injective (algebraMap O LL))
    (T : Submodule O V) : (↥T × O) ≃ₗ[O] ↥(T.prod (LinearMap.range (Algebra.linearMap O LL))) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (T.prod (LinearMap.range (Algebra.linearMap O LL)))
      (T.subtype.prodMap (Algebra.linearMap O LL)) fun x => Submodule.mem_prod.mpr ⟨x.1.2, x.2, rfl⟩)
    ⟨fun x y h => by
      have h' := congrArg Subtype.val h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (hinj (congrArg Prod.snd h')),
    by
      rintro ⟨⟨v, y⟩, hv, a, ha⟩
      exact ⟨(⟨v, hv⟩, a), Subtype.ext (Prod.ext rfl ha)⟩⟩
def extLat (hinj : Function.Injective (algebraMap O LL)) (T : LocLat G Qp LL O) (z : ↥(latticeCocycles T.L)) :
    LocLat G Qp LL O where
  V := T.V × LL
  ρ := GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions.extRep T.ρ ⟨z, z.2.1⟩
  cont := fun x => by
    haveI : ContinuousSMul LL T.V := IsModuleTopology.toContinuousSMul LL T.V
    change Continuous fun g => (T.ρ g x.1 + x.2 • (z : G → T.V) g, x.2)
    exact ((T.cont x.1).add (z.2.1.1.const_smul x.2)).prodMk continuous_const
  L :=
    { T := T.L.T.prod (LinearMap.range (Algebra.linearMap O LL))
      stable := by
        rintro g ⟨v, _⟩ ⟨hv, a, rfl⟩
        refine ⟨?_, a, rfl⟩
        change T.ρ g v + algebraMap O LL a • (z : G → T.V) g ∈ T.L.T
        rw [algebraMap_smul]
        exact T.L.T.add_mem (T.L.stable g v hv) (T.L.T.smul_mem _ (z.2.2 g (Set.mem_univ g)))
      fg := T.L.fg.prod (by
        rw [← Submodule.map_top]
        exact Module.Finite.fg_top.map _)
      free := by
        haveI := T.L.free
        exact Module.Free.of_equiv (extEquiv hinj T.L.T)
      span := by
        rw [eq_top_iff]
        rintro ⟨v, y⟩ -
        have h1 : ∀ v ∈ Submodule.span LL (T.L.T : Set T.V), ((v, 0) : T.V × LL) ∈ Submodule.span LL
            ((T.L.T.prod (LinearMap.range (Algebra.linearMap O LL)) : Submodule O (T.V × LL)) : Set (T.V × LL)) := by
          intro v hv
          induction hv using Submodule.span_induction with
          | mem w hw => exact Submodule.subset_span ⟨hw, Submodule.zero_mem _⟩
          | zero => exact Submodule.zero_mem _
          | add u w _ _ hu hw => simpa using Submodule.add_mem _ hu hw
          | smul c u _ hu => simpa using Submodule.smul_mem _ c hu
        have h2 : ((0, 1) : T.V × LL) ∈ Submodule.span LL
            ((T.L.T.prod (LinearMap.range (Algebra.linearMap O LL)) : Submodule O (T.V × LL)) : Set (T.V × LL)) :=
          Submodule.subset_span ⟨Submodule.zero_mem _, 1, by simp⟩
        have h3 := Submodule.add_mem _ (h1 v (by rw [T.L.span]; trivial)) (Submodule.smul_mem _ y h2)
        simpa using h3 }
end Lat
section Per
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL] {n : ℕ}
    {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
variable (PD emb O) in

abbrev TwistCrys : Prop :=
  ∀ (T : LocLat G Qp LL O) (U : ZMod n → Multiset ℤ) (θ : G →* Oˣ) (a : ZMod n → ℤ),
    CrysWith PD emb T.ρ U → IsCrysChar PD emb θ a →
    CrysWith PD emb (twistRep T.ρ (chiLL LL θ)) (fun i => (U i).map (· + a i)) ∧
    IsCrysChar PD emb θ⁻¹ (fun i => -a i)
variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]
end Per
section Main
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL] {n : ℕ}
    {emb : ZMod n → (K₀ →ₐ[Qp] LL)} [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]
end Main
end GlobalTheory.FiniteAdm


