-- Prove2me | Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:36:06.625433+00:00
-- url     : https://prove2.me/theorems/2a87b31d-1065-53f4-ab1c-5b4f6588e408
-- title:
--   Admissible Std
-- statement:
--   Definitions and structural lemmas for Admissible Std, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleStd.lean

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv
import Theorems.hex_e5.hex_86.Thm_GlobalTheory_AdmLoc_SameSS_of_equiv
import Theorems.hex_f4.hex_25.Thm_GlobalTheory_AdmLoc_SameSS_prod
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open TensorProduct
open scoped LaurentSeries PowerSeries Pointwise
namespace GlobalTheory.TopSteps.StdAdm
section Alg
variable {O G : Type} [CommRing O] [Group G]
variable {M N P : Type} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N] [AddCommGroup P] [Module O P]
def asModuleIso (π : Representation O G M) (π' : Representation O G N) (e : M ≃ₗ[O] N)
    (he : ∀ g x, e (π g x) = π' g (e x)) : π.asModule ≃ₗ[MonoidAlgebra O G] π'.asModule :=
  { (π.asModuleEquiv.trans (e.trans π'.asModuleEquiv.symm)).toAddEquiv with
    map_smul' := fun r x => by
      apply π'.asModuleEquiv.injective
      change e (π.asModuleEquiv (r • x)) = π'.asModuleEquiv (r • π'.asModuleEquiv.symm (e (π.asModuleEquiv x)))
      rw [Representation.asModuleEquiv_map_smul, Representation.asModuleEquiv_map_smul,
        LinearEquiv.apply_symm_apply]
      induction r using MonoidAlgebra.induction_on with
      | of g => simp [he]
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
      | smul c a ha => simp only [map_smul, LinearMap.smul_apply, ha] }
end Alg
section Lat
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL]
  [CommRing O] [Algebra O LL] [TopologicalSpace LL]
theorem finite_lat (T : LocLat G Qp LL O) : Module.Finite O ↥T.L.T := Module.Finite.iff_fg.mpr T.L.fg
def prodSubEquiv {R A B : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (p : Submodule R A) (q : Submodule R B) : ↥(p.prod q) ≃ₗ[R] (↥p × ↥q) where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
def prodLat (T T' : LocLat G Qp LL O) : LocLat G Qp LL O where
  V := T.V × T'.V
  ρ := T.ρ.prod T'.ρ
  cont := fun x => (T.cont x.1).prodMk (T'.cont x.2)
  L :=
    { T := T.L.T.prod T'.L.T
      stable := fun g x hx => ⟨T.L.stable g _ hx.1, T'.L.stable g _ hx.2⟩
      fg := T.L.fg.prod T'.L.fg
      free := by
        have := T.L.free
        have := T'.L.free
        exact Module.Free.of_equiv (prodSubEquiv T.L.T T'.L.T).symm
      span := by
        rw [eq_top_iff]
        rintro ⟨x, y⟩ -
        have hx : x ∈ Submodule.span LL (T.L.T : Set T.V) := by rw [T.L.span]; trivial
        have hy : y ∈ Submodule.span LL (T'.L.T : Set T'.V) := by rw [T'.L.span]; trivial
        have h1 := Submodule.mem_map_of_mem (f := LinearMap.inl LL T.V T'.V) hx
        have h2 := Submodule.mem_map_of_mem (f := LinearMap.inr LL T.V T'.V) hy
        rw [Submodule.map_span] at h1 h2
        have h3 : (x, y) = LinearMap.inl LL T.V T'.V x + LinearMap.inr LL T.V T'.V y := by simp
        rw [h3]
        refine Submodule.add_mem _ (Submodule.span_mono ?_ h1) (Submodule.span_mono ?_ h2)
        · rintro _ ⟨a, ha, rfl⟩; exact ⟨ha, Submodule.zero_mem _⟩
        · rintro _ ⟨a, ha, rfl⟩; exact ⟨Submodule.zero_mem _, ha⟩ }
def prodLatEquiv (T T' : LocLat G Qp LL O) : ↥(prodLat T T').L.T ≃ₗ[O] (↥T.L.T × ↥T'.L.T) :=
  prodSubEquiv T.L.T T'.L.T
def kerLattice [IsDomain O] [IsPrincipalIdealRing O] [CharZero LL] (T : LocLat G Qp LL O) {M : Type}
    [AddCommGroup M] [Module O M] [Finite M] (π : Representation O G M) (p : ↥T.L.T →ₗ[O] M)
    (hg : ∀ g x, p (latRep T.L g x) = π g (p x)) : Lattice (O := O) T.ρ where
  T := (LinearMap.ker p).map T.L.T.subtype
  stable := by
    rintro g _ ⟨x, hx, rfl⟩
    refine ⟨latRep T.L g x, ?_, rfl⟩
    have hx' : p x = 0 := hx
    change p (latRep T.L g x) = 0
    rw [hg, hx', map_zero]
  fg := by
    have := finite_lat T
    exact (IsNoetherian.noetherian _).map _
  free := by
    have := finite_lat T
    have := T.L.free
    have : Module.Free O ↥(LinearMap.ker p) := Module.free_of_finite_type_torsion_free'
    exact Module.Free.of_equiv (Submodule.equivMapOfInjective _ T.L.T.injective_subtype _)
  span := by
    rw [eq_top_iff, ← T.L.span, Submodule.span_le]
    intro y hy
    have hn : ((Nat.card M : ℕ) : LL) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have h1 : (Nat.card M) • y ∈ (LinearMap.ker p).map T.L.T.subtype := by
      refine ⟨Nat.card M • ⟨y, hy⟩, ?_, rfl⟩
      change p _ = 0
      rw [map_nsmul, card_nsmul_eq_zero']
    have h2 := Submodule.smul_mem _ ((Nat.card M : ℕ) : LL)⁻¹ (Submodule.subset_span (R := LL) h1)
    rwa [← Nat.cast_smul_eq_nsmul LL, inv_smul_smul₀ hn] at h2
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
def SumRule (PD : PeriodData G Qp K₀ K B BdR) (emb : ZMod n → (K₀ →ₐ[Qp] LL)) (O : Type) [CommRing O]
    [Algebra O LL] : Prop :=
  ∀ (T T' T'' : LocLat G Qp LL O) (U U' : ZMod n → Multiset ℤ) (e : T''.V ≃ₗ[LL] (T.V × T'.V)),
    (∀ σ x, e (T''.ρ σ x) = (T.ρ σ (e x).1, T'.ρ σ (e x).2)) → CrysWith PD emb T.ρ U →
    CrysWith PD emb T'.ρ U' → CrysWith PD emb T''.ρ (fun i => U i + U' i)
def TwistRule (PD : PeriodData G Qp K₀ K B BdR) (emb : ZMod n → (K₀ →ₐ[Qp] LL)) (O : Type) [CommRing O]
    [Algebra O LL] : Prop :=
  ∀ (T : LocLat G Qp LL O) (U : ZMod n → Multiset ℤ) (θ : G →* Oˣ) (a : ZMod n → ℤ),
    CrysWith PD emb T.ρ U → IsCrysChar PD emb θ a →
    CrysWith PD emb (twistRep T.ρ (chiLL LL θ)) (fun i => (U i).map (· + a i)) ∧
    IsCrysChar PD emb θ⁻¹ (fun i => -a i)
def QuotSum (PD : PeriodData G Qp K₀ K B BdR) (emb : ZMod n → (K₀ →ₐ[Qp] LL)) (Γ : GalData G Qp LL O) (t : ℕ)
    (Ut : ZMod n → Multiset ℤ) : Prop :=
  ∀ (M M' : Type) [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
    (π : Representation O G M) (π' : Representation O G M'),
    (∀ f : M →ₗ[O] M', (∀ σ x, f (π σ x) = π' σ (f x)) →
      Function.Surjective f → Admissible PD emb Γ t Ut π → Admissible PD emb Γ t Ut π') ∧
    (Admissible PD emb Γ t Ut π → Admissible PD emb Γ t Ut π' → Admissible PD emb Γ t Ut (π.prod π'))
end Per
end GlobalTheory.TopSteps.StdAdm


