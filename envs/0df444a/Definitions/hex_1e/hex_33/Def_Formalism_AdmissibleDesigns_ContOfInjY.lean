-- Prove2me | Definitions.hex_1e.hex_33.Def_Formalism_AdmissibleDesigns_ContOfInjY
-- name    : Formalism_AdmissibleDesigns_ContOfInjY
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:44:46.613103+00:00
-- url     : https://prove2.me/theorems/1e333218-03a1-5a8f-8ad1-83964c696905
-- title:
--   Cont Of Inj Y
-- statement:
--   Definitions and structural lemmas for Cont Of Inj Y, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ContOfInjY.lean

import Definitions.hex_8a.hex_fc.Def_Formalism_AdmissibleDesigns_YtTarget
import Definitions.hex_47.hex_00.Def_Formalism_AdmissibleDesigns_TensSubsingleton
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_81.hex_28.Thm_Formalism_MainNotions_N_KHf_locRep_mkK
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_ed.hex_8b.Thm_Formalism_RepresentationBoundsCohomology_JW_free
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
open Classical
namespace Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
section Gen
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) {Ow : Type} [CommRing Ow] [Algebra Ow LL] (eO : O ≃+* Ow)
scoped instance (priority := low) modOwY (V : Type) [AddCommGroup V] [Module (FractionRing O) V] :
    Module Ow (TrV e V) :=
  Module.compHom (TrV e V) (algebraMap Ow LL)
variable {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [Module O V] [IsScalarTower O (FractionRing O) V]
instance towOwY : IsScalarTower Ow LL (TrV e V) :=
  ⟨fun a b v => by
    show (a • b) • v = (algebraMap Ow LL a) • (b • v)
    rw [Algebra.smul_def, mul_smul]⟩
def trY (v : V) : TrV e V := v
variable {e eO}
theorem smul_OwY (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
    (c : Ow) (v : V) : (c • trY e v : TrV e V) = trY e (eO.symm c • v) := by
  show (e.symm (algebraMap Ow LL c)) • v = eO.symm c • v
  conv_lhs => rw [← RingEquiv.apply_symm_apply eO c]
  rw [heO, RingEquiv.symm_apply_apply, algebraMap_smul]
variable {M : Type} [AddCommGroup M] [Module O M]
variable (e eO) in

def latTY (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a)) :
    Submodule Ow (TrV e (MK (O := O) M)) where
  carrier := Set.range fun m : M => trY e (mkK (O := O) m)
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add (mkK (O := O) (M := M)) a b⟩
  zero_mem' := ⟨0, map_zero (mkK (O := O) (M := M))⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    refine ⟨eO.symm c • a, ?_⟩
    show trY e (mkK (O := O) (eO.symm c • a)) = c • trY e (mkK (O := O) a)
    rw [smul_OwY heO, map_smul]
def MOY (_eO : O ≃+* Ow) (M : Type) : Type := M
instance : AddCommGroup (MOY eO M) := ‹AddCommGroup M›
instance : Module O (MOY eO M) := ‹Module O M›
instance instModMOY : Module Ow (MOY eO M) := Module.compHom M eO.symm.toRingHom
variable (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
def latMapY : MOY eO M →ₗ[Ow] ↥(latTY e eO (M := M) heO) where
  toFun m := ⟨trY e (mkK (O := O) (show M from m)), m, rfl⟩
  map_add' a b := Subtype.ext (map_add (mkK (O := O) (M := M)) a b)
  map_smul' c a := Subtype.ext (by
    show trY e (mkK (O := O) (eO.symm c • (show M from a))) = c • trY e (mkK (O := O) (show M from a))
    rw [smul_OwY heO, map_smul])
theorem latMapY_bij (hinj : Function.Injective (mkK (O := O) (M := M))) :
    Function.Bijective (latMapY (eO := eO) (M := M) heO) :=
  ⟨fun a b h => hinj (congrArg Subtype.val h : trY e (mkK (O := O) (show M from a)) = trY e (mkK (show M from b))),
    fun ⟨_, m, hm⟩ => ⟨m, Subtype.ext hm⟩⟩
def latEquivY (hinj : Function.Injective (mkK (O := O) (M := M))) : MOY eO M ≃ₗ[Ow] ↥(latTY e eO (M := M) heO) :=
  LinearEquiv.ofBijective (latMapY heO) (latMapY_bij heO hinj)
def basMOY [Module.Free O M] : Basis (Module.Free.ChooseBasisIndex O M) O (MOY eO M) := Module.Free.chooseBasis O M
theorem free_MOY [Module.Free O M] : Module.Free Ow (MOY eO M) :=
  Module.Free.of_basis ((basMOY (eO := eO)).mapCoeffs eO
    (fun c (x : MOY eO M) => by
      show eO.symm (eO c) • (show M from x) = c • (show M from x)
      rw [RingEquiv.symm_apply_apply]))
theorem finite_MOY [Module.Finite O M] [Module.Free O M] : Module.Finite Ow (MOY eO M) :=
  Module.Finite.of_basis ((basMOY (eO := eO)).mapCoeffs eO
    (fun c (x : MOY eO M) => by
      show eO.symm (eO c) • (show M from x) = c • (show M from x)
      rw [RingEquiv.symm_apply_apply]))
theorem mkK_spanY (v : MK (O := O) M) : ∃ c : O, c ≠ 0 ∧ ∃ m, mkK m = c • v := by
  induction v using LocalizedModule.induction_on with
  | h m s =>
    refine ⟨(s : O), nonZeroDivisors.coe_ne_zero s, m, ?_⟩
    rw [LocalizedModule.smul'_mk]
    show LocalizedModule.mk m 1 = _
    rw [LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def]⟩
theorem mkK_injY [NoZeroSMulDivisors O M] : Function.Injective (mkK (O := O) (M := M)) := by
  intro a b h
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors O) (f := mkK (O := O) (M := M)) h
  rw [Submonoid.smul_def, Submonoid.smul_def] at hc
  exact smul_right_injective M (nonZeroDivisors.coe_ne_zero c) hc
variable {Γ G : Type} [Group Γ] [Group G] (ι : G →* Γ)
def latY [Module.Finite O M] [Module.Free O M] [NoZeroSMulDivisors O M] (ρM : Representation O Γ M) :
    Lattice (O := Ow) (repL e (locRep ρM) ι) where
  T := latTY e eO heO
  stable g := by
    rintro _ ⟨m, rfl⟩
    exact ⟨ρM (ι g) m, (locRep_mkK ρM (ι g) m).symm⟩
  fg := by
    haveI := finite_MOY (eO := eO) (M := M)
    haveI : Module.Finite Ow ↥(latTY e eO (M := M) heO) := Module.Finite.equiv (latEquivY heO mkK_injY)
    exact (Module.Finite.iff_fg).1 inferInstance
  free := by
    haveI := free_MOY (eO := eO) (M := M)
    exact Module.Free.of_equiv (latEquivY heO mkK_injY)
  span := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨c, hc, m, hm⟩ := mkK_spanY (O := O) (show MK (O := O) M from v)
    have hk : algebraMap O (FractionRing O) c ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc)
    have hv0 : (show MK (O := O) M from v) = (algebraMap O (FractionRing O) c)⁻¹ • mkK m := by
      rw [hm, ← algebraMap_smul (FractionRing O) c (show MK (O := O) M from v), smul_smul, inv_mul_cancel₀ hk, one_smul]
    have hv : v = e (algebraMap O (FractionRing O) c)⁻¹ • trY e (mkK (O := O) m) := by
      show (show MK (O := O) M from v) = e.symm (e (algebraMap O (FractionRing O) c)⁻¹) • mkK m
      rw [RingEquiv.symm_apply_apply, hv0]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
end Gen
section Gen2
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  {e : FractionRing O ≃+* LL} {Ow : Type} [CommRing Ow] [Algebra Ow LL] {eO : O ≃+* Ow}
  (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
  {Γ G : Type} [Group Γ] [Group G] (ι : G →* Γ)
  {N : Type} [AddCommGroup N] [Module O N]
variable (e) in

def eLin : TrV e (FractionRing O) →ₗ[LL] LL where
  toFun x := e (show FractionRing O from x)
  map_add' x y := map_add e _ _
  map_smul' c x := by
    show e (e.symm c * (show FractionRing O from x)) = c * e (show FractionRing O from x)
    rw [map_mul, RingEquiv.apply_symm_apply]
variable (e N) in

def pY : TrV e (MK (O := O) (N × O)) →ₗ[LL] LL :=
  eLin e ∘ₗ trL e (liftK (V := FractionRing O) (Algebra.linearMap O (FractionRing O) ∘ₗ LinearMap.snd O N O))
end Gen2
end Formalism.MainNotions.N.K.TBa
end


