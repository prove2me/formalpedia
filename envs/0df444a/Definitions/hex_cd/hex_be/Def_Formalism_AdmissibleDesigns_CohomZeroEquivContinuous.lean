-- Prove2me | Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
-- name    : Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T18:39:33.204331+00:00
-- url     : https://prove2.me/theorems/cdbeac6a-62f8-58c6-af76-6c6c6a9319c9
-- title:
--   Cohom Zero Equiv Continuous
-- statement:
--   Definitions and structural lemmas for Cohom Zero Equiv Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CohomZeroEquivContinuous.lean

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_61.hex_84.Thm_Formalism_NG_IdempotentImageSmul_bwd_fwd
import Theorems.hex_70.hex_d5.Thm_Formalism_NG_IdempotentImageSmul_fwd_bwd
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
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
attribute [local simp] Formalism.NG.epsMap_apply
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
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
namespace Formalism.MainNotions.N.KDim
open Formalism.MainNotions.N.KHf
section Trans
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) {Qp : Type} [Field Qp] [Algebra Qp LL]
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR) (ι : G →* Γ)
  {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [Module O V] [IsScalarTower O (FractionRing O) V]
  (ρ : Representation O Γ V)
def cobK : V →ₗ[FractionRing O] (Γ → V) where
  toFun v γ := ρ γ v - v
  map_add' u v := by
    funext γ
    simp only [map_add, Pi.add_apply]
    abel
  map_smul' k v := by
    funext γ
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]
    rw [smulK (ρ γ) k v]
def fwd : ↥(finZ e PD ρ ι) →ₛₗ[(e : FractionRing O →+* LL)] ↥(finiteCocycles PD (repL e ρ ι)) where
  toFun c := ⟨fun g => (c.1 (ι g) : TrV e V), c.2⟩
  map_add' _ _ := rfl
  map_smul' k c := by
    apply Subtype.ext
    funext g
    show k • c.1 (ι g) = e.symm (e k) • c.1 (ι g)
    rw [RingEquiv.symm_apply_apply]
variable {ι} (hι : Function.Bijective ι)
include hι
def bwd : ↥(finiteCocycles PD (repL e ρ ι)) →ₛₗ[(e.symm : LL →+* FractionRing O)] ↥(finZ e PD ρ ι) where
  toFun c := ⟨fun γ => (c.1 ((Equiv.ofBijective ι hι).symm γ) : V), by
    show (fun g => (c.1 ((Equiv.ofBijective ι hι).symm (ι g)) : TrV e V)) ∈ finiteCocycles PD (repL e ρ ι)
    have h : (fun g => (c.1 ((Equiv.ofBijective ι hι).symm (ι g)) : TrV e V)) = c.1 := by
      funext g
      have : (Equiv.ofBijective ι hι).symm (ι g) = g := (Equiv.ofBijective ι hι).symm_apply_apply g
      rw [this]
    rw [h]
    exact c.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem bwd_fwd (c : ↥(finZ e PD ρ ι)) : bwd e PD ρ hι (fwd e PD ι ρ c) = c := by
  apply Subtype.ext
  funext γ
  exact congrArg c.1 ((Equiv.ofBijective ι hι).apply_symm_apply γ)
theorem fwd_bwd (c : ↥(finiteCocycles PD (repL e ρ ι))) : fwd e PD ι ρ (bwd e PD ρ hι c) = c := by
  apply Subtype.ext
  funext g
  exact congrArg c.1 ((Equiv.ofBijective ι hι).symm_apply_apply g)
theorem mem_cob_iff (c : ↥(finZ e PD ρ ι)) :
    c.1 ∈ LinearMap.range (cobK ρ) ↔ (fwd e PD ι ρ c).1 ∈ B1 (repL e ρ ι) := by
  rw [B1, LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(show TrV e V from v), ?_⟩
    funext g
    exact congrFun hv (ι g)
  · rintro ⟨w, hw⟩
    refine ⟨(show V from w), ?_⟩
    funext γ
    obtain ⟨g, rfl⟩ := hι.2 γ
    exact congrFun hw g
def fwdQ : (↥(finZ e PD ρ ι) ⧸ (LinearMap.range (cobK ρ)).comap (finZ e PD ρ ι).subtype) →ₛₗ[(e : FractionRing O →+* LL)]
    FiniteCohomology PD (repL e ρ ι) :=
  Submodule.mapQ ((LinearMap.range (cobK ρ)).comap (finZ e PD ρ ι).subtype)
    ((B1 (repL e ρ ι)).comap (finiteCocycles PD (repL e ρ ι)).subtype) (fwd e PD ι ρ)
    (by intro c hc; exact (mem_cob_iff e PD ρ hι c).1 hc)
def quotEquiv : (↥(finZ e PD ρ ι) ⧸ (LinearMap.range (cobK ρ)).comap (finZ e PD ρ ι).subtype) ≃+
    FiniteCohomology PD (repL e ρ ι) where
  toFun := fwdQ e PD ρ hι
  invFun := Submodule.mapQ ((B1 (repL e ρ ι)).comap (finiteCocycles PD (repL e ρ ι)).subtype)
    ((LinearMap.range (cobK ρ)).comap (finZ e PD ρ ι).subtype) (bwd e PD ρ hι) (by
    intro c hc
    have h : (fwd e PD ι ρ (bwd e PD ρ hι c)).1 ∈ B1 (repL e ρ ι) := by
      rw [fwd_bwd]
      exact hc
    exact (mem_cob_iff e PD ρ hι _).2 h)
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H c => exact congrArg Submodule.Quotient.mk (bwd_fwd e PD ρ hι c)
  right_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H c => exact congrArg Submodule.Quotient.mk (fwd_bwd e PD ρ hι c)
  map_add' x y := map_add (fwdQ e PD ρ hι) x y
omit hι in
theorem mem_H0V' {W : Type} [AddCommGroup W] [Module LL W] (σ : Representation LL G W) (v : W) :
    v ∈ H0V σ ↔ ∀ g, σ g v = v := by
  simp only [H0V, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]
def cohomZeroEquivContinuous : ↥(LinearMap.ker (cobK ρ)) ≃+ ↥(H0V (repL e ρ ι)) where
  toFun v := ⟨(v.1 : TrV e V), by
    refine (mem_H0V' (repL e ρ ι) _).2 (fun g => ?_)
    have h := congrFun (LinearMap.mem_ker.mp v.2) (ι g)
    exact sub_eq_zero.mp h⟩
  invFun v := ⟨(show V from v.1), by
    show (show V from v.1) ∈ LinearMap.ker (cobK ρ)
    rw [LinearMap.mem_ker]
    funext γ
    obtain ⟨g, rfl⟩ := hι.2 γ
    have h2 := (mem_H0V' (repL e ρ ι) _).1 v.2 g
    exact sub_eq_zero.mpr h2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
omit hι [TopologicalSpace LL] in

theorem finDim_TrV [FiniteDimensional (FractionRing O) V] : FiniteDimensional LL (TrV e V) := by
  have h : Module.rank (FractionRing O) V = Module.rank LL (TrV e V) :=
    rank_eq_of_equiv_equiv e (AddEquiv.refl V) e.bijective (fun k v => by
      show k • v = e.symm (e k) • v
      rw [RingEquiv.symm_apply_apply])
  have h1 : Module.rank (FractionRing O) V < Cardinal.aleph0 := Module.rank_lt_aleph0_iff.mpr inferInstance
  rw [h] at h1
  exact Module.rank_lt_aleph0_iff.mp h1
end Trans
section Count
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [Fintype (K →ₐ[Qp] LL)]
def FilLow {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V) : Prop :=
  ∀ τ : K →ₐ[Qp] LL, FiniteDimensional LL ↥(DdRE PD ρ τ) ∧
    ∃ lo : ℤ, lo ≤ 0 ∧ ∀ a, a ≤ lo → FildR PD ρ τ a = DdRE PD ρ τ
end Count
section Low
open Classical
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable (ρ : Representation LL G V)
end Low
section Rec
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG Classical
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
theorem col_over (l : K.Col i dc) : K.plOf i dc (K.colIdx i dc l) ∈ placesOver D.host.E (D.nd.l i) := by
  have hmem : l.1 ∈ K.plSet i dc := by
    unfold K.plSet
    simp only [Finset.mem_union]
    exact Or.inl (Or.inr l.2)
  have hidx : K.plOf i dc (K.colIdx i dc l) = l.1 := by
    unfold K.plOf K.colIdx K.idx
    rw [dif_pos hmem, dif_pos ((K.plSet i dc).equivFin ⟨l.1, hmem⟩).isLt]
    simp
  rw [hidx]
  exact (dc.cover l.1).mp (Or.inr l.2)
abbrev repX (x' : X') (n : ℕ) (hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)) :
    letI := evalModO i (R' := R') x'
    Representation (Br.LL D.nbr i _ hn) (Br.G D.nbr i _ hn)
      (TrV (eK (D.nbr i _ hn)) (EvalSp (D.nd.O i) d R' x')) :=
  letI := evalModO i (R' := R') x'
  haveI := evalTower i (R' := R') x'
  repL (eK (D.nbr i _ hn)) (repE i dc r χ x' n) (Br.iota D.nbr i _ hn)
abbrev repW (n : ℕ) (hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)) :
    Representation (Br.LL D.nbr i _ hn) (Br.G D.nbr i _ hn) (Fin D.R.r → Br.LL D.nbr i _ hn) :=
  matRep (Br.loc D.nbr i _ hn (WpO D.nd i ρ π))
def ContX (x' : X') (l : K.Col i dc) : Prop :=
  letI := evalModO i (R' := R') x'
  ∀ v, Continuous fun g => repX i dc r χ x' (K.colIdx i dc l) (col_over i dc l) g v
def CrysX (x' : X') (l : K.Col i dc) : Prop :=
  letI := evalModO i (R' := R') x'
  IsCrys (Br.PD D.loc D.nbr i _ (col_over i dc l)) (repX i dc r χ x' (K.colIdx i dc l) (col_over i dc l))
def NegX (x' : X') (l : K.Col i dc) : Prop :=
  letI := evalModO i (R' := R') x'
  ∀ τ a, a < 0 →
    multV (Br.PD D.loc D.nbr i _ (col_over i dc l)) (repX i dc r χ x' (K.colIdx i dc l) (col_over i dc l)) τ a =
      multV (Br.PD D.loc D.nbr i _ (col_over i dc l)) (repW i dc ρ π (K.colIdx i dc l) (col_over i dc l)) τ a
def FilLowX (x' : X') (l : K.Col i dc) : Prop :=
  letI := evalModO i (R' := R') x'
  FilLow (Br.PD D.loc D.nbr i _ (col_over i dc l)) (repX i dc r χ x' (K.colIdx i dc l) (col_over i dc l))
def FinX (x' : X') (l : K.Col i dc) : Prop :=
  letI := evalModO i (R' := R') x'
  FiniteDimensional (Br.LL D.nbr i _ (col_over i dc l))
    (FiniteCohomology (Br.PD D.loc D.nbr i _ (col_over i dc l)) (repX i dc r χ x' (K.colIdx i dc l) (col_over i dc l)))
def GoodW (l : K.Col i dc) : Prop :=
  IsCrys (Br.PD D.loc D.nbr i _ (col_over i dc l)) (repW i dc ρ π (K.colIdx i dc l) (col_over i dc l)) ∧
    (∀ v, Continuous fun g => repW i dc ρ π (K.colIdx i dc l) (col_over i dc l) g v) ∧
    FilLow (Br.PD D.loc D.nbr i _ (col_over i dc l)) (repW i dc ρ π (K.colIdx i dc l) (col_over i dc l))
end Rec
section Main
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG Classical
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
end Main
section Dr
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG Classical
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
def grepX (x' : X') (l : K.Col i dc) (hc : ContX i dc r χ x' l) :
    GRep (Br.G D.nbr i _ (col_over i dc l)) ℚ_[D.nd.l i] (Br.LL D.nbr i _ (col_over i dc l))
      (Br.OLL D.nbr i _ (col_over i dc l)) :=
  letI := evalModO i (R' := R') x'
  haveI := evalTower i (R' := R') x'
  letI mO : Module (Br.OLL D.nbr i _ (col_over i dc l))
      (TrV (eK (D.nbr i _ (col_over i dc l))) (EvalSp (D.nd.O i) d R' x')) :=
    Module.compHom _ (algebraMap (Br.OLL D.nbr i _ (col_over i dc l)) (Br.LL D.nbr i _ (col_over i dc l)))
  haveI tO : IsScalarTower (Br.OLL D.nbr i _ (col_over i dc l)) (Br.LL D.nbr i _ (col_over i dc l))
      (TrV (eK (D.nbr i _ (col_over i dc l))) (EvalSp (D.nd.O i) d R' x')) :=
    ⟨fun a b v => by
      show (a • b) • v = (algebraMap _ (Br.LL D.nbr i _ (col_over i dc l)) a) • (b • v)
      rw [Algebra.smul_def, mul_smul]⟩
  haveI := finDim_TrV (V := EvalSp (D.nd.O i) d R' x') (eK (D.nbr i _ (col_over i dc l)))
  { V := TrV (eK (D.nbr i _ (col_over i dc l))) (EvalSp (D.nd.O i) d R' x')
    modO := mO
    towO := tO
    ρ := repX i dc r χ x' (K.colIdx i dc l) (col_over i dc l)
    cont := hc }
def grepW (l : K.Col i dc)
    (hc : ∀ v, Continuous fun g => repW i dc ρ π (K.colIdx i dc l) (col_over i dc l) g v) :
    GRep (Br.G D.nbr i _ (col_over i dc l)) ℚ_[D.nd.l i] (Br.LL D.nbr i _ (col_over i dc l))
      (Br.OLL D.nbr i _ (col_over i dc l)) where
  V := Fin D.R.r → Br.LL D.nbr i _ (col_over i dc l)
  ρ := repW i dc ρ π (K.colIdx i dc l) (col_over i dc l)
  cont := hc
end Dr
section Main2
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG Classical
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
def CrysW (l : K.Col i dc) : Prop :=
  IsCrys (Br.PD D.loc D.nbr i _ (col_over i dc l)) (repW i dc ρ π (K.colIdx i dc l) (col_over i dc l))
def ContW (l : K.Col i dc) : Prop :=
  ∀ v, Continuous fun g => repW i dc ρ π (K.colIdx i dc l) (col_over i dc l) g v
end Main2
section EvalU
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X d G : Type}
  [Fintype d] [DecidableEq d] [Group G] {t : ℕ} {bl : d → Fin (t + 1)}
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData O X d G t bl) {T : Subalgebra O (X → O)} {r₀ : G →* (X → Matrix d d O)}
  {π₀ : X} {χ₁ ε : G →* Oˣ} {g₀ : G} {eB e₁ s : X → Matrix d d O}
end EvalU
section Ident
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG Classical
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) {bl : Fin D.R.nV → Fin (D.R.t + 1)}
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t bl)
def phiX (x' : Dd.X') {LL : Type} [Field LL] (e : FractionRing (D.nd.O i) ≃+* LL) :
    TrV e (EvalSp (D.nd.O i) (Fin D.R.nV) Dd.R' x') ≃ₗ[LL] (Fin D.R.nV → LL) where
  toFun v j := e ((show Fin D.R.nV → FractionRing (D.nd.O i) from v) j)
  invFun w := (show EvalSp (D.nd.O i) (Fin D.R.nV) Dd.R' x' from fun j => e.symm (w j))
  map_add' u v := by
    funext j
    exact map_add e _ _
  map_smul' c v := by
    funext j
    show e (e.symm c * (show Fin D.R.nV → FractionRing (D.nd.O i) from v) j) = c * e _
    rw [map_mul, RingEquiv.apply_symm_apply]
  left_inv v := by
    funext j
    exact e.symm_apply_apply _
  right_inv w := by
    funext j
    exact e.apply_symm_apply _
end Ident
end Formalism.MainNotions.N.KDim


