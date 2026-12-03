-- Prove2me | Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
-- name    : Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T18:45:52.963147+00:00
-- url     : https://prove2.me/theorems/32495e1d-c9f9-5b44-9ffa-adccd1e18d26
-- title:
--   Mem Integral Span Iff Image
-- statement:
--   Definitions and structural lemmas for Mem Integral Span Iff Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemIntegralSpanIffImage.lean

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_21.hex_5f.Thm_Formalism_MainNotions_N_KBKa_mk_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_ba.hex_d4.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_add
import Theorems.hex_16.hex_07.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_zero
import Theorems.hex_ed.hex_8b.Thm_Formalism_RepresentationBoundsCohomology_JW_free
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_02.hex_af.Thm_Formalism_ResultantValuation_ParabolicCounting_smul_def
import Theorems.hex_48.hex_1c.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyApp_F_eq
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.NG.epsMap_apply
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Classical Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.NG
namespace Formalism.MainNotions.N.KTate
open Formalism.MainNotions.N.KHf
section Gen
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) (OL : Type) [CommRing OL] [Algebra OL LL] {Qp : Type} [Field Qp] [Algebra Qp LL]
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [Module O V] [IsScalarTower O (FractionRing O) V]
  [FiniteDimensional (FractionRing O) V]
abbrev modOL : Module OL (TrV e V) := Module.compHom _ (algebraMap OL LL)
theorem towOL : @IsScalarTower OL LL (TrV e V) _ _ (modOL e OL).toSMul := by
  letI := modOL (V := V) e OL
  exact ⟨fun a b v => by
    show (a • b) • v = (algebraMap OL LL a) • (b • v)
    rw [Algebra.smul_def, mul_smul]⟩
def grepV (ρ : Representation O Γ V) (ι : G →* Γ) (hc : ∀ v : TrV e V, Continuous fun g => repL e ρ ι g v) :
    GRep G Qp LL OL :=
  { V := TrV e V
    modO := modOL (V := V) e OL
    towO := towOL (V := V) e OL
    fd := KDim.finDim_TrV (V := V) e
    ρ := repL e ρ ι
    cont := hc }
variable {OL} (σ : O ≃+* OL) (hσ : ∀ c : O, algebraMap OL LL (σ c) = e (algebraMap O (FractionRing O) c))
variable {n : Type} [Fintype n] (bV : Basis n (FractionRing O) V)
def latT : @Submodule OL (TrV e V) _ _ (modOL (V := V) e OL) :=
  letI := modOL (V := V) e OL
  Submodule.span OL (Set.range fun j => (show TrV e V from bV j))
end Gen
abbrev tr {O : Type} [CommRing O] {LL : Type} [Field LL] (e : FractionRing O ≃+* LL) {V : Type} (v : V) : TrV e V := v
section Lat
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) {OL : Type} [CommRing OL] [Algebra OL LL] {Qp : Type} [Field Qp] [Algebra Qp LL]
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [Module O V] [IsScalarTower O (FractionRing O) V]
  [FiniteDimensional (FractionRing O) V]
  (σ : O ≃+* OL) (hσ : ∀ c : O, algebraMap OL LL (σ c) = e (algebraMap O (FractionRing O) c))
  {n : Type} [Fintype n] (bV : Basis n (FractionRing O) V)
  {L : Type} [AddCommGroup L] [Module O L] (bL : Basis n O L) (iL : L →ₗ[O] V) (hb : ∀ j, iL (bL j) = bV j)
include hσ hb in
theorem iL_mem_latT (m : L) : letI := modOL (V := V) e OL
    tr e (iL m) ∈ latT e (OL := OL) bV := by
  letI := modOL (V := V) e OL
  have hm : tr e (iL m) = ∑ j, σ (bL.repr m j) • tr e (bV j) := by
    show iL m = ∑ j, e.symm (algebraMap OL LL (σ (bL.repr m j))) • bV j
    conv_lhs => rw [← bL.sum_repr m]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hb, hσ, RingEquiv.symm_apply_apply, algebraMap_smul]
  rw [hm]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
include hσ hb in
theorem exists_of_mem_latT (x : TrV e V) (hx : letI := modOL (V := V) e OL; x ∈ latT e (OL := OL) bV) :
    ∃ m : L, tr e (iL m) = x := by
  letI := modOL (V := V) e OL
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨bL j, hb j⟩
  | zero => exact ⟨0, map_zero iL⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add iL a b⟩
  | smul o x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨σ.symm o • a, ?_⟩
    show iL (σ.symm o • a) = e.symm (algebraMap OL LL o) • iL a
    rw [map_smul]
    conv_rhs => rw [← RingEquiv.apply_symm_apply σ o]
    rw [hσ, RingEquiv.symm_apply_apply, algebraMap_smul]
include hσ in
theorem linInd_latT : letI := modOL (V := V) e OL
    LinearIndependent OL (fun j => tr e (bV j)) := by
  letI := modOL (V := V) e OL
  rw [Fintype.linearIndependent_iff]
  intro o ho j
  have h2 : ∑ k, (e.symm (algebraMap OL LL (o k))) • bV k = 0 := ho
  have h3 := (Fintype.linearIndependent_iff.mp bV.linearIndependent) _ h2 j
  obtain ⟨c, hc⟩ := σ.surjective (o j)
  rw [← hc, hσ, RingEquiv.symm_apply_apply] at h3
  have : c = 0 := IsFractionRing.injective O (FractionRing O) (h3.trans (map_zero _).symm)
  rw [← hc, this, map_zero]
theorem span_latT : letI := modOL (V := V) e OL
    Submodule.span LL ((latT e (OL := OL) bV : Set (TrV e V))) = ⊤ := by
  letI := modOL (V := V) e OL
  rw [eq_top_iff]
  intro v _
  have hv := bV.sum_repr (show V from v)
  have h : v = ∑ j, e (bV.repr v j) • tr e (bV j) := by
    show (v : V) = ∑ j, e.symm (e (bV.repr v j)) • bV j
    simp only [RingEquiv.symm_apply_apply]
    exact hv.symm
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Submodule.subset_span ⟨j, rfl⟩))
include hσ in
theorem free_latT : letI := modOL (V := V) e OL
    Module.Free OL ↥(latT e (OL := OL) bV) := by
  letI := modOL (V := V) e OL
  exact Module.Free.of_basis (Basis.span (linInd_latT e σ hσ bV))
def latV (ρ : Representation O Γ V) (ι : G →* Γ) (hc : ∀ v : TrV e V, Continuous fun g => repL e ρ ι g v)
    (ρL : Representation O Γ L) (hiL : ∀ γ m, iL (ρL γ m) = ρ γ (iL m)) :
    Lattice (O := OL) (grepV e OL (Qp := Qp) ρ ι hc).ρ where
  T := latT e (OL := OL) (V := V) bV
  stable g x hx := by
    obtain ⟨m, hm⟩ := exists_of_mem_latT e σ hσ bV bL iL hb (show TrV e V from x) hx
    have h : (grepV e OL (Qp := Qp) ρ ι hc).ρ g x = tr e (iL (ρL (ι g) m)) := by
      rw [← hm, hiL]
      rfl
    rw [h]
    exact iL_mem_latT e σ hσ bV bL iL hb _
  fg := Submodule.fg_span (Set.finite_range _)
  free := free_latT e (V := V) σ hσ bV
  span := span_latT e (V := V) bV
end Lat
section FinFf
variable {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) {OL : Type} [CommRing OL] [Algebra OL LL] {Qp : Type} [Field Qp] [Algebra Qp LL]
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR)
  {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [Module O V] [IsScalarTower O (FractionRing O) V]
  [FiniteDimensional (FractionRing O) V]
  (σ : O ≃+* OL) (hσ : ∀ c : O, algebraMap OL LL (σ c) = e (algebraMap O (FractionRing O) c))
  {n : Type} [Fintype n] (bV : Basis n (FractionRing O) V)
  {L : Type} [AddCommGroup L] [Module O L] (bL : Basis n O L) (iL : L →ₗ[O] V) (hb : ∀ j, iL (bL j) = bV j)
  (ρ : Representation O Γ V) (ι : G →* Γ) (hc : ∀ v : TrV e V, Continuous fun g => repL e ρ ι g v)
  (ρL : Representation O Γ L) (hiL : ∀ γ m, iL (ρL γ m) = ρ γ (iL m))
theorem transp_mem (p : ↥((KFin.finPreG iL (finZ e PD ρ ι)).comap (coZ1s ρL).subtype)) :
    (fun g => tr e (iL (((p : coZ1s ρL) : Γ → L) (ι g)))) ∈
      latticeCocycles (latV e σ hσ bV bL iL hb (Qp := Qp) ρ ι hc ρL hiL) := by
  have hp : (fun g => tr e (iL (((p : coZ1s ρL) : Γ → L) (ι g)))) ∈ finiteCocycles PD (repL e ρ ι) := p.2
  exact ⟨hp.1, fun g _ => iL_mem_latT e σ hσ bV bL iL hb _⟩
def transportToH1Lattice :
    letI := Module.compHom (LatticeCohomology (latV e σ hσ bV bL iL hb (Qp := Qp) ρ ι hc ρL hiL)) σ.toRingHom
    ↥((KFin.finPreG iL (finZ e PD ρ ι)).comap (coZ1s ρL).subtype) →ₗ[O]
      LatticeCohomology (latV e σ hσ bV bL iL hb (Qp := Qp) ρ ι hc ρL hiL) :=
  letI := Module.compHom (LatticeCohomology (latV e σ hσ bV bL iL hb (Qp := Qp) ρ ι hc ρL hiL)) σ.toRingHom
  { toFun := fun p => Submodule.Quotient.mk ⟨_, transp_mem e PD σ hσ bV bL iL hb ρ ι hc ρL hiL p⟩
    map_add' := fun p q => by
      rw [← Submodule.Quotient.mk_add]
      congr 1
      exact Subtype.ext (funext fun g => map_add iL _ _)
    map_smul' := fun c p => by
      show _ = (σ c : OL) • (Submodule.Quotient.mk _ : LatticeCohomology (latV e σ hσ bV bL iL hb (Qp := Qp) ρ ι hc ρL hiL))
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      refine Subtype.ext (funext fun g => ?_)
      show iL (c • ((p : coZ1s ρL) : Γ → L) (ι g)) = e.symm (algebraMap OL LL (σ c)) • iL (((p : coZ1s ρL) : Γ → L) (ι g))
      rw [hσ, RingEquiv.symm_apply_apply, algebraMap_smul, map_smul] }
end FinFf
section Cpt
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL OL : Type} [Field Qp] [Field LL] [Algebra Qp LL]
  [CommRing OL] [IsDomain OL] [Algebra OL LL] [TopologicalSpace LL] (A : GRep G Qp LL OL)
def DivT (T : Submodule OL A.V) : Prop := ∀ v : A.V, ∃ a : OL, a ≠ 0 ∧ a • v ∈ T
theorem cont_smulOL (a : OL) : Continuous fun w : A.V => a • w := by
  have h : (fun w : A.V => a • w) = fun w => (algebraMap OL LL a) • w := funext fun w => (algebraMap_smul LL a w).symm
  rw [h]
  exact continuous_const_smul _
theorem bound_compact (T : Submodule OL A.V) (hopen : IsOpen (T : Set A.V)) (hdiv : DivT A T) (S : Set A.V)
    (hS : IsCompact S) : ∃ a : OL, a ≠ 0 ∧ ∀ v ∈ S, a • v ∈ T := by
  choose f hf0 hfT using hdiv
  have hU : ∀ v, IsOpen {w : A.V | f v • w ∈ T} := fun v => hopen.preimage (cont_smulOL A (f v))
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun v => {w : A.V | f v • w ∈ T}) hU
    (fun w _ => Set.mem_iUnion.2 ⟨w, hfT w⟩)
  refine ⟨∏ v ∈ t, f v, Finset.prod_ne_zero_iff.2 fun v _ => hf0 v, fun w hw => ?_⟩
  obtain ⟨v, hv, hwv⟩ := Set.mem_iUnion₂.1 (ht hw)
  rw [← Finset.mul_prod_erase t f hv, mul_comm, mul_smul]
  exact T.smul_mem _ hwv
variable [CompactSpace G]
def incT (LA : Lattice (O := OL) A.ρ) : ↥(latticeCocycles LA) →ₗ[OL] ↥(continuousCocycles A.ρ) where
  toFun c := ⟨c.1, c.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def h1TV (LA : Lattice (O := OL) A.ρ) :
    letI := Module.compHom (H1V A.ρ) (algebraMap OL LL)
    LatticeCohomology LA →ₗ[OL] H1V A.ρ :=
  letI := Module.compHom (H1V A.ρ) (algebraMap OL LL)
  Submodule.liftQ _
    { toFun := fun c => Submodule.Quotient.mk (incT A LA c)
      map_add' := fun _ _ => rfl
      map_smul' := fun a c => by
        show (Submodule.Quotient.mk (incT A LA (a • c)) : H1V A.ρ) =
          (algebraMap OL LL a) • (Submodule.Quotient.mk (incT A LA c) : H1V A.ρ)
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        exact Subtype.ext (funext fun g => (algebraMap_smul LL a _).symm) }
    (by
      rintro c hc
      obtain ⟨x, _, hx⟩ := hc
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, hx⟩)
end Cpt
section Stab
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL OL : Type} [Field Qp] [Field LL] [Algebra Qp LL]
  [CommRing OL] [IsDomain OL] [Algebra OL LL] [TopologicalSpace LL] (A : GRep G Qp LL OL)
  {n : Type} [Fintype n] (b : Basis n LL A.V)
def T0 : Submodule OL A.V where
  carrier := {x | ∀ j, b.equivFun x j ∈ Set.range (algebraMap OL LL)}
  zero_mem' j := ⟨0, by simp⟩
  add_mem' {x y} hx hy j := by
    obtain ⟨a, ha⟩ := hx j
    obtain ⟨c, hc⟩ := hy j
    exact ⟨a + c, by simp [ha, hc]⟩
  smul_mem' o x hx j := by
    obtain ⟨a, ha⟩ := hx j
    refine ⟨o * a, ?_⟩
    show _ = b.equivFun (o • x) j
    rw [← algebraMap_smul LL o x, map_smul, Pi.smul_apply, ← ha, smul_eq_mul, map_mul]
theorem mem_integral_span (x : A.V) : x ∈ T0 A b ↔ ∀ j, b.equivFun x j ∈ Set.range (algebraMap OL LL) := Iff.rfl
theorem integral_span_open [IsTopologicalRing LL] (hO : IsOpen (Set.range (algebraMap OL LL))) :
    IsOpen ((T0 A b : Submodule OL A.V) : Set A.V) := by
  have hc : Continuous b.equivFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
  have h : ((T0 A b : Submodule OL A.V) : Set A.V) =
      b.equivFun ⁻¹' (Set.univ.pi fun _ => Set.range (algebraMap OL LL)) := by
    ext x
    simp [mem_integral_span]
  rw [h]
  exact (isOpen_set_pi Set.finite_univ fun _ _ => hO).preimage hc
theorem integral_span_divisible [IsFractionRing OL LL] : DivT A (T0 A b) := by
  intro v
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors OL) Finset.univ
    (fun j => b.equivFun v j)
  refine ⟨a, nonZeroDivisors.ne_zero a.2, fun j => ?_⟩
  obtain ⟨c, hc⟩ := ha j (Finset.mem_univ j)
  refine ⟨c, ?_⟩
  rw [hc, ← algebraMap_smul LL (a : OL) v, map_smul, Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
theorem basis_mem_integral_span (j : n) : b j ∈ T0 A b := by
  intro k
  rw [Basis.equivFun_self]
  by_cases h : j = k
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, by rw [map_zero, if_neg h]⟩
theorem integral_span_coordinates (x : A.V) (hx : x ∈ T0 A b) : ∃ o : n → OL, x = ∑ j, o j • b j := by
  choose o ho using hx
  refine ⟨o, ?_⟩
  conv_lhs => rw [← b.sum_equivFun x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ho j, algebraMap_smul]
def Tst : Submodule OL A.V := Submodule.span OL (⋃ g : G, A.ρ g '' (T0 A b : Set A.V))
theorem integral_span_le_stable : T0 A b ≤ Tst A b := fun x hx =>
  Submodule.subset_span (Set.mem_iUnion.2 ⟨1, x, hx, by simp⟩)
theorem Tst_stable (g : G) (x : A.V) (hx : x ∈ Tst A b) : A.ρ g x ∈ Tst A b := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    refine Submodule.subset_span (Set.mem_iUnion.2 ⟨g * h, y, hy, ?_⟩)
    rw [map_mul]
    rfl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul o x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ _ hx
theorem Tst_bound [CompactSpace G] (hopen : IsOpen ((T0 A b : Submodule OL A.V) : Set A.V))
    (hdiv : DivT A (T0 A b)) : ∃ a : OL, a ≠ 0 ∧ ∀ x ∈ Tst A b, a • x ∈ T0 A b := by
  have hS : IsCompact (⋃ j, Set.range fun g => A.ρ g (b j)) :=
    isCompact_iUnion fun j => isCompact_range (A.cont (b j))
  obtain ⟨a, ha, hb⟩ := bound_compact A (T0 A b) hopen hdiv _ hS
  refine ⟨a, ha, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨o, rfl⟩ := integral_span_coordinates A b y hy
    rw [map_sum, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [LinearMap.map_smul_of_tower, smul_comm]
    exact Submodule.smul_mem _ _ (hb _ (Set.mem_iUnion.2 ⟨j, g, rfl⟩))
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul o x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
theorem noZero (hinj : Function.Injective (algebraMap OL LL)) : NoZeroSMulDivisors OL A.V :=
  ⟨fun {c x} h => by
    rw [← algebraMap_smul LL c x] at h
    rcases smul_eq_zero.1 h with h | h
    · exact Or.inl (hinj (h.trans (map_zero _).symm))
    · exact Or.inr h⟩
def latSt [CompactSpace G] [IsNoetherianRing OL] [IsPrincipalIdealRing OL] [IsTopologicalRing LL]
    (hO : IsOpen (Set.range (algebraMap OL LL))) [IsFractionRing OL LL] : Lattice (O := OL) A.ρ where
  T := Tst A b
  stable := Tst_stable A b
  fg := by
    have hinj : Function.Injective (algebraMap OL LL) := IsFractionRing.injective OL LL
    obtain ⟨a, ha, hab⟩ := Tst_bound A b (integral_span_open A b hO) (integral_span_divisible A b)
    haveI : Module.Finite OL ↥(Submodule.span OL (Set.range b)) :=
      Module.Finite.span_of_finite OL (Set.finite_range b)
    haveI := noZero A hinj
    let f : ↥(Tst A b) →ₗ[OL] ↥(Submodule.span OL (Set.range b)) :=
      { toFun := fun x => ⟨a • x.1, by
          obtain ⟨o, ho⟩ := integral_span_coordinates A b _ (hab x.1 x.2)
          rw [ho]
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
        map_add' := fun x y => Subtype.ext (smul_add a x.1 y.1)
        map_smul' := fun o x => Subtype.ext (smul_comm a o x.1) }
    have hf : Function.Injective f := fun x y h => by
      have h' : a • (x.1 - y.1) = 0 := by
        rw [smul_sub]
        exact sub_eq_zero.2 (congrArg Subtype.val h)
      rcases smul_eq_zero.1 h' with h0 | h0
      · exact absurd h0 ha
      · exact Subtype.ext (sub_eq_zero.1 h0)
    haveI : Module.Finite OL ↥(Tst A b) := Module.Finite.of_injective f hf
    exact Module.Finite.iff_fg.1 inferInstance
  free := by
    haveI := noZero A (IsFractionRing.injective OL LL)
    haveI : Module.Finite OL ↥(Tst A b) := by
      have hinj : Function.Injective (algebraMap OL LL) := IsFractionRing.injective OL LL
      obtain ⟨a, ha, hab⟩ := Tst_bound A b (integral_span_open A b hO) (integral_span_divisible A b)
      haveI : Module.Finite OL ↥(Submodule.span OL (Set.range b)) :=
        Module.Finite.span_of_finite OL (Set.finite_range b)
      let f : ↥(Tst A b) →ₗ[OL] ↥(Submodule.span OL (Set.range b)) :=
        { toFun := fun x => ⟨a • x.1, by
            obtain ⟨o, ho⟩ := integral_span_coordinates A b _ (hab x.1 x.2)
            rw [ho]
            exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
          map_add' := fun x y => Subtype.ext (smul_add a x.1 y.1)
          map_smul' := fun o x => Subtype.ext (smul_comm a o x.1) }
      have hf : Function.Injective f := fun x y h => by
        have h' : a • (x.1 - y.1) = 0 := by
          rw [smul_sub]
          exact sub_eq_zero.2 (congrArg Subtype.val h)
        rcases smul_eq_zero.1 h' with h0 | h0
        · exact absurd h0 ha
        · exact Subtype.ext (sub_eq_zero.1 h0)
      exact Module.Finite.of_injective f hf
    exact Module.free_of_finite_type_torsion_free'
  span := by
    rw [eq_top_iff, ← b.span_eq]
    exact Submodule.span_le.2 fun x ⟨j, hj⟩ => hj ▸ Submodule.subset_span (integral_span_le_stable A b (basis_mem_integral_span A b j))
end Stab
section Rank
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) {OL : Type} [CommRing OL] [IsDomain OL] [Algebra OL LL] {Qp : Type} [Field Qp]
  [Algebra Qp LL]
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR)
  {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [Module O V] [IsScalarTower O (FractionRing O) V]
  [FiniteDimensional (FractionRing O) V]
  (σ : O ≃+* OL) (hσ : ∀ c : O, algebraMap OL LL (σ c) = e (algebraMap O (FractionRing O) c))
  {n : Type} [Fintype n] (bV : Basis n (FractionRing O) V)
  {L : Type} [AddCommGroup L] [Module O L] (bL : Basis n O L) (iL : L →ₗ[O] V) (hb : ∀ j, iL (bL j) = bV j)
  (ρ : Representation O Γ V) (ι : G →* Γ) (hc : ∀ v : TrV e V, Continuous fun g => repL e ρ ι g v)
  (ρL : Representation O Γ L) (hiL : ∀ γ m, iL (ρL γ m) = ρ γ (iL m))
abbrev QF := ↥(finZ e PD ρ ι) ⧸ (LinearMap.range (KDim.cobK ρ)).comap (finZ e PD ρ ι).subtype
abbrev PF := (KFin.finPreG iL (finZ e PD ρ ι)).comap (coZ1s ρL).subtype
def thet0 : ↥(PF e PD iL ρ ι ρL) →ₗ[O] QF e PD ρ ι where
  toFun p := Submodule.Quotient.mk ⟨fun γ => iL (((p : coZ1s ρL) : Γ → L) γ), p.2⟩
  map_add' p q := by
    rw [← Submodule.Quotient.mk_add]
    congr 1
    exact Subtype.ext (funext fun γ => map_add iL _ _)
  map_smul' c p := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (funext fun γ => map_smul iL c _)
abbrev hF : ↥(PF e PD iL ρ ι ρL) →ₗ[O] H1z ρL :=
  (Submodule.mkQ ((coB1 ρL).comap (coZ1s ρL).subtype)).comp (PF e PD iL ρ ι ρL).subtype
include hiL in
theorem ker_le : LinearMap.ker (hF e PD iL ρ ι ρL) ≤ LinearMap.ker (thet0 e PD iL ρ ι ρL) := by
  intro p hp
  rw [LinearMap.mem_ker] at hp ⊢
  have h := (Submodule.Quotient.mk_eq_zero _).mp hp
  obtain ⟨m, hm⟩ := h
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨iL m, funext fun γ => ?_⟩
  have h2 : ((p : coZ1s ρL) : Γ → L) γ = ρL γ m - m := (congrFun hm γ).symm
  show ρ γ (iL m) - iL m = iL (((p : coZ1s ρL) : Γ → L) γ)
  rw [h2, map_sub, hiL]
theorem F_eq : KFin.FfG ρL iL (finZ e PD ρ ι) = LinearMap.range (hF e PD iL ρ ι ρL) := by
  rw [LinearMap.range_comp, Submodule.range_subtype]
  rfl
def thet : ↥(KFin.FfG ρL iL (finZ e PD ρ ι)) →ₗ[O] QF e PD ρ ι :=
  ((LinearMap.ker (hF e PD iL ρ ι ρL)).liftQ (thet0 e PD iL ρ ι ρL) (ker_le e PD iL ρ ι ρL hiL)).comp
    (((hF e PD iL ρ ι ρL).quotKerEquivRange).symm.toLinearMap.comp
      (LinearEquiv.ofEq _ _ (F_eq e PD iL ρ ι ρL)).toLinearMap)
end Rank
section RankLoc
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) {OL : Type} [CommRing OL] [IsDomain OL] [Algebra OL LL] {Qp : Type} [Field Qp]
  [Algebra Qp LL]
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR)
  {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [Module O V] [IsScalarTower O (FractionRing O) V]
  [FiniteDimensional (FractionRing O) V]
  (σ : O ≃+* OL) (hσ : ∀ c : O, algebraMap OL LL (σ c) = e (algebraMap O (FractionRing O) c))
  {n : Type} [Fintype n] (bV : Basis n (FractionRing O) V)
  {L : Type} [AddCommGroup L] [Module O L] (bL : Basis n O L) (iL : L →ₗ[O] V) (hb : ∀ j, iL (bL j) = bV j)
  (ρ : Representation O Γ V) (ι : G →* Γ) (hc : ∀ v : TrV e V, Continuous fun g => repL e ρ ι g v)
  (ρL : Representation O Γ L) (hiL : ∀ γ m, iL (ρL γ m) = ρ γ (iL m))
def bA : Basis n LL (grepV e OL (Qp := Qp) ρ ι hc).V :=
  Basis.ofEquivFun
    { toFun := fun v j => e (bV.equivFun (show V from v) j)
      invFun := fun f => (bV.equivFun.symm fun j => e.symm (f j) : V)
      map_add' := fun u v => funext fun j => by
        have h : bV.equivFun ((show V from u) + (show V from v)) j =
            bV.equivFun (show V from u) j + bV.equivFun (show V from v) j := by
          rw [map_add]
          rfl
        exact (congrArg e h).trans (map_add e _ _)
      map_smul' := fun c v => funext fun j => by
        have h : bV.equivFun (e.symm c • (show V from v)) j = e.symm c * bV.equivFun (show V from v) j := by
          rw [map_smul]
          rfl
        show e (bV.equivFun (e.symm c • (show V from v)) j) = c * e (bV.equivFun (show V from v) j)
        rw [h, map_mul, RingEquiv.apply_symm_apply]
      left_inv := fun v => by
        show bV.equivFun.symm (fun j => e.symm (e (bV.equivFun (show V from v) j))) = (show V from v)
        simp only [RingEquiv.symm_apply_apply]
        exact bV.equivFun.symm_apply_apply _
      right_inv := fun f => funext fun j => by
        show e (bV.equivFun (bV.equivFun.symm fun j => e.symm (f j)) j) = f j
        rw [LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] }
variable [IsTopologicalRing LL] [IsFractionRing OL LL]
variable [CompactSpace G]
end RankLoc
section RankThm
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) {OL : Type} [CommRing OL] [IsDomain OL] [Algebra OL LL] {Qp : Type} [Field Qp]
  [Algebra Qp LL]
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR)
  {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [Module O V] [IsScalarTower O (FractionRing O) V]
  [FiniteDimensional (FractionRing O) V]
  (σ : O ≃+* OL) (hσ : ∀ c : O, algebraMap OL LL (σ c) = e (algebraMap O (FractionRing O) c))
  {n : Type} [Fintype n] (bV : Basis n (FractionRing O) V)
  {L : Type} [AddCommGroup L] [Module O L] (bL : Basis n O L) (iL : L →ₗ[O] V) (hb : ∀ j, iL (bL j) = bV j)
  (ρ : Representation O Γ V) (ι : G →* Γ) (hc : ∀ v : TrV e V, Continuous fun g => repL e ρ ι g v)
  (ρL : Representation O Γ L) (hiL : ∀ γ m, iL (ρL γ m) = ρ γ (iL m))
  [IsTopologicalRing LL] [IsFractionRing OL LL] [CompactSpace G]
end RankThm
section Rec
open Formalism.MainNotions Formalism.MainNotions.N Formalism.RepresentationBoundsCohomology.SF NumberField IsDedekindDomain
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
abbrev bVr : Basis {a // RepresentationBoundsCohomology.blk D.R a = 0} (FractionRing (D.nd.O i)) (KFin.Vr i Dd) :=
  Pi.basisFun (FractionRing (D.nd.O i)) {a // RepresentationBoundsCohomology.blk D.R a = 0}
abbrev bLr : Basis {a // RepresentationBoundsCohomology.blk D.R a = 0} (D.nd.O i) (KFin.Lr i Dd) :=
  Pi.basisFun (D.nd.O i) {a // RepresentationBoundsCohomology.blk D.R a = 0}
instance finDimVr : FiniteDimensional (FractionRing (D.nd.O i)) (KFin.Vr i Dd) :=
  inferInstanceAs (FiniteDimensional (FractionRing (D.nd.O i)) ({a // RepresentationBoundsCohomology.blk D.R a = 0} → FractionRing (D.nd.O i)))
end Rec
section RecRank
open Formalism.MainNotions Formalism.MainNotions.N Formalism.RepresentationBoundsCohomology.SF NumberField IsDedekindDomain
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
def DimV (l : K.Col i dc) : Prop :=
  Module.finrank (Br.LL D.nbr i _ (KDim.col_over i dc l))
      (FiniteCohomology (Br.PD D.loc D.nbr i _ (KDim.col_over i dc l))
        (repL (eK (D.nbr i _ (KDim.col_over i dc l))) (KFin.ρV i dc Dd l) (Br.iota D.nbr i _ (KDim.col_over i dc l)))) =
    Module.finrank (Br.LL D.nbr i _ (KDim.col_over i dc l))
      (FiniteCohomology (Br.PD D.loc D.nbr i _ (KDim.col_over i dc l))
        (KDim.repW i dc ρ π (K.colIdx i dc l) (KDim.col_over i dc l)))
end RecRank
section RecX
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
end RecX
section Final
open Formalism.MainNotions Formalism.MainNotions.N Formalism.RepresentationBoundsCohomology.SF NumberField IsDedekindDomain
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
end Final
section FinalX
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
end FinalX
section RecOrb
open Formalism.MainNotions Formalism.MainNotions.N Formalism.RepresentationBoundsCohomology.SF NumberField IsDedekindDomain
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i) (g0 : GE D.nd)
  (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i)))
end RecOrb
section IsoH1f
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ Kk : Type} [Field Qp] [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V W : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [AddCommGroup W] [Module LL W] [Module Qp W] [IsScalarTower Qp LL W]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
    [TopologicalSpace W] [ContinuousAdd W] [ContinuousConstSMul LL W]
    (ρ : Representation LL G V) (ρ' : Representation LL G W)
end IsoH1f
section RecIso
open Formalism.MainNotions Formalism.MainNotions.N Formalism.RepresentationBoundsCohomology.SF NumberField IsDedekindDomain
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
def IsoV (l : K.Col i dc) : Prop :=
  ∃ f : TrV (eK (D.nbr i _ (KDim.col_over i dc l))) (KFin.Vr i Dd) ≃ₗ[Br.LL D.nbr i _ (KDim.col_over i dc l)]
      (Fin D.R.r → Br.LL D.nbr i _ (KDim.col_over i dc l)),
    ∀ g v, f (repL (eK (D.nbr i _ (KDim.col_over i dc l))) (KFin.ρV i dc Dd l)
        (Br.iota D.nbr i _ (KDim.col_over i dc l)) g v) =
      KDim.repW i dc ρ π (K.colIdx i dc l) (KDim.col_over i dc l) g (f v)
end RecIso
end Formalism.MainNotions.N.KTate


