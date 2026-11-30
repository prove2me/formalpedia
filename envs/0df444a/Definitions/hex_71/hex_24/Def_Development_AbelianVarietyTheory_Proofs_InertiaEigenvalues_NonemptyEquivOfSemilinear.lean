-- Prove2me | Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSemilinear
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSemilinear
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:19:10.58305+00:00
-- url     : https://prove2.me/theorems/712466fe-b4cf-4c19-8ac7-215297cc09c0
-- title:
--   Nonempty Equiv Of Semilinear
-- statement:
--   Definitions and structural lemmas for Nonempty Equiv Of Semilinear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivOfSemilinear.lean

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv
import Theorems.hex_e5.hex_86.Thm_GlobalTheory_AdmLoc_SameSS_of_equiv
import Theorems.hex_45.hex_38.Thm_GlobalTheory_AdmLoc_SameSS_piRep
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_64.hex_7c.Thm_GlobalTheory_AdmLoc_twistRep_apply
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open scoped LaurentSeries PowerSeries Pointwise
namespace GlobalTheory.BasePairs
section Semi
variable {R R' : Type} [Ring R] [Ring R'] (σ : R →+* R') [RingHomSurjective σ]
variable {M N X Y : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup X] [Module R' X] [AddCommGroup Y] [Module R' Y]
def mapSeries (f : M →ₛₗ[σ] X) (hf : Function.Bijective f) (s : CompositionSeries (Submodule R M)) :
    CompositionSeries (Submodule R' X) where
  length := s.length
  toFun := fun i => Submodule.orderIsoMapComapOfBijective f hf (s i)
  step := fun i => (apply_covBy_apply_iff (Submodule.orderIsoMapComapOfBijective f hf)).mpr (s.step i)
end Semi
section Res
variable {O k G : Type} [CommRing O] [Field k] [Algebra O k] [Group G]
def twHom (k : Type) [Field k] [Algebra O k] (θ : G →* Oˣ) : MonoidAlgebra O G →ₐ[O] MonoidAlgebra k G :=
  MonoidAlgebra.lift _ _ _
    { toFun := fun g => MonoidAlgebra.single g (algebraMap O k ((θ g)⁻¹ : Oˣ))
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun g h => by simp [MonoidAlgebra.single_mul_single, mul_comm] }
theorem twHom_single (θ : G →* Oˣ) (g : G) (a : O) :
    twHom k θ (MonoidAlgebra.single g a) = MonoidAlgebra.single g (algebraMap O k (a * ((θ g)⁻¹ : Oˣ))) := by
  rw [twHom, MonoidAlgebra.lift_single]
  change a • MonoidAlgebra.single g (algebraMap O k ((θ g)⁻¹ : Oˣ)) = _
  rw [MonoidAlgebra.smul_single, map_mul, Algebra.smul_def]
variable {M N X Y : Type} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
  [AddCommGroup X] [Module k X] [Module O X] [IsScalarTower O k X]
  [AddCommGroup Y] [Module k Y] [Module O Y] [IsScalarTower O k Y]
def twSemi (θ : G →* Oˣ) (π : Representation O G M) (α : Representation k G X) (e : M →ₗ[O] X)
    (he : ∀ g x, e (twistRep π θ g x) = α g (e x)) :
    π.asModule →ₛₗ[(twHom k θ : MonoidAlgebra O G →+* MonoidAlgebra k G)] α.asModule where
  toFun x := α.asModuleEquiv.symm (e (π.asModuleEquiv x))
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    apply α.asModuleEquiv.injective
    rw [Representation.asModuleEquiv_map_smul, Representation.asModuleEquiv_map_smul,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | single g c =>
      rw [RingHom.coe_coe, twHom_single, Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
        LinearMap.smul_apply, LinearMap.smul_apply, ← he, twistRep_apply, algebraMap_smul, map_smul, map_smul,
        smul_smul]
      simp
end Res
section Fun
variable {k G : Type} [Field k] [Group G] {l n : ℕ} {R : RingPG k l}
def IsTrace (F : DFun R n G) (A : Ob k G) (N : Lats k n A.m) (C : Ob k G) (L : Lats k n C.m) : Prop :=
  ∃ a, IsHom A C a ∧ Function.Injective a ∧ N = F.pre A C a L
end Fun
section Arith
variable {n r : ℕ} (D : TopData n r)
end Arith
section Lat
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL]
  [CommRing O] [Algebra O LL] [TopologicalSpace LL]
def piLattice {μ : ℕ} (T : LocLat G Qp LL O) (F : Fin μ → LocLat G Qp LL O) (e : T.V ≃ₗ[LL] (∀ j, (F j).V))
    (he : ∀ g x j, e (T.ρ g x) j = (F j).ρ g (e x j)) :
    {L : Lattice (O := O) T.ρ // ∃ u : ↥L.T ≃ₗ[O] (∀ j, ↥(F j).L.T), ∀ x j, (u x j : (F j).V) = e x j} := by
  let N : Submodule O T.V := (Submodule.pi Set.univ fun j => (F j).L.T).comap (e.restrictScalars O).toLinearMap
  let u : ↥N ≃ₗ[O] (∀ j, ↥(F j).L.T) :=
    { toFun := fun x j => ⟨e x j, x.2 j trivial⟩
      invFun := fun y => ⟨e.symm fun j => y j, fun j _ => by
        change e (e.symm _) j ∈ _
        rw [LinearEquiv.apply_symm_apply]; exact (y j).2⟩
      map_add' := fun x y => funext fun j => Subtype.ext (congrFun (map_add e x.1 y.1) j)
      map_smul' := fun c x => funext fun j => Subtype.ext (congrFun (map_smul (e.restrictScalars O) c x.1) j)
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun y => funext fun j => Subtype.ext (congrFun (e.apply_symm_apply fun j => y j) j) }
  have hfin : ∀ j, Module.Finite O ↥(F j).L.T := fun j => StdAdm.finite_lat (F j)
  have hfree : ∀ j, Module.Free O ↥(F j).L.T := fun j => (F j).L.free
  refine ⟨{ T := N, stable := fun g x hx j _ => ?_, fg := ?_, free := Module.Free.of_equiv u.symm, span := ?_ },
    u, fun _ _ => rfl⟩
  · change e (T.ρ g x) j ∈ _
    rw [he]
    exact (F j).L.stable g _ (hx j trivial)
  · exact Module.Finite.iff_fg.mp (Module.Finite.equiv u.symm)
  · rw [eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    rw [← Finset.univ_sum_single y, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hy : y j ∈ Submodule.span LL ((F j).L.T : Set (F j).V) := by rw [(F j).L.span]; trivial
    have h1 := Submodule.mem_map_of_mem
      (f := e.symm.toLinearMap.comp (LinearMap.single LL (fun j => (F j).V) j)) hy
    rw [Submodule.map_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨a, ha, rfl⟩ i _
    change e (e.symm (Pi.single j a)) i ∈ _
    rw [LinearEquiv.apply_symm_apply]
    by_cases h : i = j
    · subst h; rw [Pi.single_eq_same]; exact ha
    · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _
def piLoc [IsTopologicalRing LL] {μ : ℕ} (F : Fin μ → LocLat G Qp LL O) : LocLat G Qp LL O where
  V := ∀ j, (F j).V
  ρ := piRep fun j => (F j).ρ
  cont := fun x => continuous_pi fun j => (F j).cont (x j)
  L :=
    { T := Submodule.pi Set.univ fun j => (F j).L.T
      stable := fun g x hx j _ => (F j).L.stable g _ (hx j trivial)
      fg := Submodule.fg_pi fun j => (F j).L.fg
      free := by
        have hfree : ∀ j, Module.Free O ↥(F j).L.T := fun j => (F j).L.free
        let u : ↥(Submodule.pi Set.univ fun j => (F j).L.T) ≃ₗ[O] (∀ j, ↥(F j).L.T) :=
          { toFun := fun x j => ⟨x.1 j, x.2 j trivial⟩
            invFun := fun y => ⟨fun j => y j, fun j _ => (y j).2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Module.Free.of_equiv u.symm
      span := by
        rw [eq_top_iff]
        intro y _
        rw [← Finset.univ_sum_single y]
        refine Submodule.sum_mem _ fun j _ => ?_
        have hy : y j ∈ Submodule.span LL ((F j).L.T : Set (F j).V) := by rw [(F j).L.span]; trivial
        have h1 := Submodule.mem_map_of_mem (f := LinearMap.single LL (fun j => (F j).V) j) hy
        rw [Submodule.map_span] at h1
        refine Submodule.span_mono ?_ h1
        rintro _ ⟨a, ha, rfl⟩ i _
        change Pi.single (M := fun j => (F j).V) j a i ∈ _
        by_cases h : i = j
        · subst h; rw [Pi.single_eq_same]; exact ha
        · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _ }
variable {k : Type} [Field k] [Algebra O k]
end Lat
section Per
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O}
end Per
end GlobalTheory.BasePairs


