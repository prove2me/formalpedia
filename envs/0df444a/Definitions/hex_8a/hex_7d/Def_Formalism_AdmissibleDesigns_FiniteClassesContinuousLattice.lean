-- Prove2me | Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
-- name    : Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:36:25.210156+00:00
-- url     : https://prove2.me/theorems/8a7d9710-a961-5d1f-96b8-8630e2d8489b
-- title:
--   Finite Classes Continuous Lattice
-- statement:
--   Definitions and structural lemmas for Finite Classes Continuous Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesContinuousLattice.lean

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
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
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
namespace Formalism.MainNotions.N.KHf
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations
section Onto
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O)
theorem toLLK_surj : Function.Surjective (Br.toLLK Bw) := by
  intro y
  have halg : IsAlgebraic ℚ_[l] y := Algebra.IsAlgebraic.isAlgebraic y
  have halg' : IsAlgebraic ℤ_[l] y := (IsFractionRing.isAlgebraic_iff ℤ_[l] ℚ_[l] (Br.LLw Bw)).mpr halg
  obtain ⟨n, hn, hint⟩ := IsAlgebraic.exists_integral_multiple halg'
  let x : Formalism.BasicNotions.Loc.OL Bw.LL := ⟨n • y, hint⟩
  have hn' : algebraMap ℤ_[l] (Br.LLw Bw) n ≠ 0 := by
    intro h0
    apply hn
    have : algebraMap ℚ_[l] (Br.LLw Bw) (algebraMap ℤ_[l] ℚ_[l] n) = 0 := by
      rw [← IsScalarTower.algebraMap_apply]; exact h0
    have h2 := (algebraMap ℚ_[l] (Br.LLw Bw)).injective (this.trans (map_zero _).symm)
    exact (IsFractionRing.injective ℤ_[l] ℚ_[l]) (h2.trans (map_zero _).symm)
  refine ⟨algebraMap O (FractionRing O) (Bw.eO.symm x) /
    algebraMap O (FractionRing O) (Bw.eO.symm (algebraMap ℤ_[l] (Formalism.BasicNotions.Loc.OL Bw.LL) n)), ?_⟩
  rw [map_div₀, Br.toLLK_alg, Br.toLLK_alg, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  rw [← IsScalarTower.algebraMap_apply, div_eq_iff hn']
  change n • y = y * _
  rw [Algebra.smul_def, mul_comm]
def eK : FractionRing O ≃+* Br.LLw Bw :=
  RingEquiv.ofBijective (Br.toLLK Bw) ⟨(Br.toLLK Bw).injective, toLLK_surj Bw⟩
end Onto
section Tr
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] (e : FractionRing O ≃+* LL)
def TrV (_e : FractionRing O ≃+* LL) (V : Type) : Type := V
variable {V : Type} [AddCommGroup V] [Module (FractionRing O) V]
instance : AddCommGroup (TrV e V) := ‹AddCommGroup V›
instance instModLL : Module LL (TrV e V) := Module.compHom V e.symm.toRingHom
variable {Qp : Type} [Field Qp] [Algebra Qp LL]
instance instModQp : Module Qp (TrV e V) := Module.compHom V (e.symm.toRingHom.comp (algebraMap Qp LL))
instance : IsScalarTower Qp LL (TrV e V) :=
  ⟨fun c a v => by
    show (e.symm (c • a)) • (show V from v) = (e.symm (algebraMap Qp LL c)) • ((e.symm a) • (show V from v))
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
variable [TopologicalSpace LL]
instance instTop : TopologicalSpace (TrV e V) := moduleTopology LL (TrV e V)
instance : IsModuleTopology LL (TrV e V) := ⟨rfl⟩
instance : ContinuousAdd (TrV e V) := IsModuleTopology.toContinuousAdd LL (TrV e V)
instance : ContinuousSMul LL (TrV e V) := IsModuleTopology.toContinuousSMul LL (TrV e V)
instance : ContinuousNeg (TrV e V) := ⟨by
  have h : (fun v : TrV e V => -v) = fun v => (-1 : LL) • v := by
    funext v
    rw [neg_one_smul]
  rw [h]
  exact continuous_const_smul _⟩
instance : IsTopologicalAddGroup (TrV e V) where
variable [Module O V] [IsScalarTower O (FractionRing O) V]
  {W : Type} [AddCommGroup W] [Module (FractionRing O) W] [Module O W] [IsScalarTower O (FractionRing O) W]
theorem smulK (f : V →ₗ[O] W) (k : FractionRing O) (v : V) : f (k • v) = k • f v :=
  (LinearMap.extendScalarsOfIsLocalization (nonZeroDivisors O) (FractionRing O) f).map_smul k v
def trL (f : V →ₗ[O] W) : TrV e V →ₗ[LL] TrV e W where
  toFun v := (f v : W)
  map_add' u v := f.map_add u v
  map_smul' c v := smulK f (e.symm c) v
variable {Γ G : Type} [Group Γ] [Group G]
def repL (ρ : Representation O Γ V) (ι : G →* Γ) : Representation LL G (TrV e V) where
  toFun g := trL e (ρ (ι g))
  map_one' := LinearMap.ext fun v => by
    show ρ (ι 1) v = v
    simp only [map_one]
    rfl
  map_mul' g h := LinearMap.ext fun v => by
    show ρ (ι (g * h)) v = ρ (ι g) (ρ (ι h) v)
    simp only [map_mul]
    rfl
variable [TopologicalSpace G] {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR)
def finZ (ρ : Representation O Γ V) (ι : G →* Γ) : Submodule (FractionRing O) (Γ → V) where
  carrier := {c | (fun g => (c (ι g) : TrV e V)) ∈ finiteCocycles PD (repL e ρ ι)}
  zero_mem' := (finiteCocycles PD (repL e ρ ι)).zero_mem
  add_mem' ha hb := (finiteCocycles PD (repL e ρ ι)).add_mem ha hb
  smul_mem' k c hc := by
    have h := (finiteCocycles PD (repL e ρ ι)).smul_mem (e k) hc
    have heq : (show G → TrV e V from fun g => (k • c) (ι g)) =
        e k • (show G → TrV e V from fun g => c (ι g)) := by
      funext g
      show k • c (ι g) = e.symm (e k) • c (ι g)
      rw [RingEquiv.symm_apply_apply]
    show (show G → TrV e V from fun g => (k • c) (ι g)) ∈ finiteCocycles PD (repL e ρ ι)
    rw [heq]
    exact h
end Tr
section Cls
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
  {M : Type} [AddCommGroup M] [Module O M]
def finPre (φ : M →ₗ[O] V) : Submodule O (Γ → M) :=
  ((finZ e PD ρ ι).restrictScalars O).comap (LinearMap.compLeft φ Γ)
def finiteClassesModel (ρM : Representation O Γ M) (φ : M →ₗ[O] V) : Submodule O (Formalism.NG.H1z ρM) :=
  ((finPre e PD ι ρ φ).comap (Formalism.NG.coZ1s ρM).subtype).map (Submodule.mkQ _)
def finiteClassesContinuous [TopologicalSpace Γ] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul O M]
    (ρM : Representation O Γ M) (φ : M →ₗ[O] V) : Submodule O (ReciprocityTheory.Gal.H1 ρM) :=
  ((finPre e PD ι ρ φ).comap (ReciprocityTheory.Gal.Z1 ρM).subtype).map (Submodule.mkQ _)
abbrev MK (M : Type) [AddCommGroup M] [Module O M] : Type := LocalizedModule (nonZeroDivisors O) M
abbrev mkK : M →ₗ[O] MK (O := O) M := LocalizedModule.mkLinearMap (nonZeroDivisors O) M
def locRep (ρM : Representation O Γ M) : Representation O Γ (MK (O := O) M) where
  toFun g := (LocalizedModule.map (nonZeroDivisors O) (ρM g)).restrictScalars O
  map_one' := LinearMap.ext fun x => by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      show LocalizedModule.map (nonZeroDivisors O) (ρM 1) (LocalizedModule.mk m s) = LocalizedModule.mk m s
      rw [LocalizedModule.map_mk, map_one]
      rfl
  map_mul' g h := LinearMap.ext fun x => by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      show LocalizedModule.map (nonZeroDivisors O) (ρM (g * h)) (LocalizedModule.mk m s) =
        LocalizedModule.map (nonZeroDivisors O) (ρM g)
          (LocalizedModule.map (nonZeroDivisors O) (ρM h) (LocalizedModule.mk m s))
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk, map_mul]
      rfl
def finLoc (ρM : Representation O Γ M) : Submodule O (Γ → M) :=
  finPre e PD ι (locRep ρM) mkK
def finiteClassesModelLattice (ρM : Representation O Γ M) : Submodule O (Formalism.NG.H1z ρM) :=
  finiteClassesModel e PD ι (locRep ρM) ρM mkK
def finiteClassesContinuousLattice [TopologicalSpace Γ] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul O M]
    (ρM : Representation O Γ M) : Submodule O (ReciprocityTheory.Gal.H1 ρM) :=
  finiteClassesContinuous e PD ι (locRep ρM) ρM mkK
theorem isUnit_end (s : nonZeroDivisors O) :
    IsUnit ((algebraMap O (Module.End O V)) (s : O)) := by
  have hs : algebraMap O (FractionRing O) (s : O) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
  rw [Module.End.isUnit_iff]
  constructor
  · intro a b hab
    have hab' : algebraMap O (FractionRing O) (s : O) • a = algebraMap O (FractionRing O) (s : O) • b := by
      simpa [algebraMap_smul] using hab
    exact smul_right_injective V hs hab'
  · intro y
    refine ⟨(algebraMap O (FractionRing O) (s : O))⁻¹ • y, ?_⟩
    show (s : O) • ((algebraMap O (FractionRing O) (s : O))⁻¹ • y) = y
    rw [← algebraMap_smul (FractionRing O) (s : O), smul_smul, mul_inv_cancel₀ hs, one_smul]
def liftK (f : M →ₗ[O] V) : MK (O := O) M →ₗ[O] V :=
  IsLocalizedModule.lift (nonZeroDivisors O) mkK f (isUnit_end (V := V))
end Cls
section Rec
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
abbrev Γn (n : ℕ) : Subgroup (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) := Formalism.RepresentationBoundsCohomology.FIN.decs D.host.E (K.Aw i dc) n
def fZ (n : ℕ) {V : Type} [AddCommGroup V] [Module (FractionRing (D.nd.O i)) V] [Module (D.nd.O i) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V] (ρ : Representation (D.nd.O i) ↥(Γn i dc n) V) :
    Submodule (FractionRing (D.nd.O i)) (↥(Γn i dc n) → V) :=
  if hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i) then
    finZ (eK (D.nbr i _ hn)) (Br.PD D.loc D.nbr i _ hn) ρ (Br.iota D.nbr i _ hn)
  else ⊤
section Gen
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module (FractionRing (D.nd.O i)) V] [Module (D.nd.O i) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V] (ρ : Representation (D.nd.O i) ↥(Γn i dc n) V)
  {M : Type} [AddCommGroup M] [Module (D.nd.O i) M]
variable (n) in

def fPre (φ : M →ₗ[D.nd.O i] V) : Submodule (D.nd.O i) (↥(Γn i dc n) → M) :=
  ((fZ i dc n ρ).restrictScalars (D.nd.O i)).comap (LinearMap.compLeft φ _)
variable (n) in

def finiteClassesCocyclesMap (ρM : Representation (D.nd.O i) ↥(Γn i dc n) M) (φ : M →ₗ[D.nd.O i] V) :
    Submodule (D.nd.O i) (Formalism.NG.H1z ρM) :=
  ((fPre i dc n ρ φ).comap (Formalism.NG.coZ1s ρM).subtype).map (Submodule.mkQ _)
variable (n) in

def finiteClassesContinuousMap [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul (D.nd.O i) M]
    (ρM : Representation (D.nd.O i) ↥(Γn i dc n) M) (φ : M →ₗ[D.nd.O i] V) :
    Submodule (D.nd.O i) (ReciprocityTheory.Gal.H1 ρM) :=
  ((fPre i dc n ρ φ).comap (ReciprocityTheory.Gal.Z1 ρM).subtype).map (Submodule.mkQ _)
end Gen
section GenL
variable (n : ℕ) {M : Type} [AddCommGroup M] [Module (D.nd.O i) M]
def finiteClassesLocalModel (ρM : Representation (D.nd.O i) ↥(Γn i dc n) M) : Submodule (D.nd.O i) (Formalism.NG.H1z ρM) :=
  finiteClassesCocyclesMap i dc n (locRep ρM) ρM mkK
def finiteClassesContinuousLocal [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul (D.nd.O i) M]
    (ρM : Representation (D.nd.O i) ↥(Γn i dc n) M) : Submodule (D.nd.O i) (ReciprocityTheory.Gal.H1 ρM) :=
  finiteClassesContinuousMap i dc n (locRep ρM) ρM mkK
end GenL
end Rec
section Dict
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
theorem smulComm_O {A V : Type} [Ring A] [AddCommGroup V] [Module A V] [Module (FractionRing (D.nd.O i)) V]
    [SMulCommClass A (FractionRing (D.nd.O i)) V] [Module (D.nd.O i) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V] : SMulCommClass A (D.nd.O i) V :=
  ⟨fun a c v => by
    rw [← algebraMap_smul (FractionRing (D.nd.O i)) c v, ← algebraMap_smul (FractionRing (D.nd.O i)) c (a • v),
      smul_comm]⟩
section Rows
variable [TopologicalSpace (FractionRing (D.nd.O i))] [IsTopologicalAddGroup (FractionRing (D.nd.O i))]
  [ContinuousSMul (D.nd.O i) (FractionRing (D.nd.O i))] [IsDiscreteValuationRing (D.nd.O i)]
  (VT VT' : ℕ → Type)
  [∀ w, AddCommGroup (VT w)] [∀ w, Module (D.nd.O i) (VT w)] [∀ w, TopologicalSpace (VT w)]
  [∀ w, IsTopologicalAddGroup (VT w)] [∀ w, ContinuousSMul (D.nd.O i) (VT w)]
  [∀ w, Module (FractionRing (D.nd.O i)) (VT w)] [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (VT w)]
  [∀ w, AddCommGroup (VT' w)] [∀ w, Module (D.nd.O i) (VT' w)] [∀ w, TopologicalSpace (VT' w)]
  [∀ w, IsTopologicalAddGroup (VT' w)] [∀ w, ContinuousSMul (D.nd.O i) (VT' w)]
  [∀ w, Module (FractionRing (D.nd.O i)) (VT' w)] [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (VT' w)]
  (Dat : ∀ w, Formalism.RepresentationBoundsCohomology.LOC.LatData (D.nd.O i) ↥(Γn i dc w) (VT w) (VT' w))
  [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
  [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
  [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
  [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
def HfW (w : ℕ) : Submodule (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT) :=
  Submodule.span (FractionRing (D.nd.O i))
    (finiteClassesContinuousMap i dc w (Dat w).ρT (Dat w).ρT LinearMap.id : Set (ReciprocityTheory.Gal.H1 (Dat w).ρT))
def Hf₂ (w : ℕ) : Submodule (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT') :=
  Submodule.span (FractionRing (D.nd.O i))
    (finiteClassesContinuousMap i dc w (Dat w).ρT' (Dat w).ρT' LinearMap.id : Set (ReciprocityTheory.Gal.H1 (Dat w).ρT'))
def Fs (w : ℕ) : Submodule (D.nd.O i) (ReciprocityTheory.Gal.H1 (Dat w).ρTl') :=
  ((Hf₂ i dc VT VT' Dat w).restrictScalars (D.nd.O i)).comap (Dat w).j'
def BKa (w : ℕ) : Prop :=
  ∀ a, a ∈ HfW i dc VT VT' Dat w ↔ ∀ b ∈ Hf₂ i dc VT VT' Dat w, ReciprocityTheory.ChartRestriction.T2.cupFG (Dat w) a b = 0
end Rows
def Hf₁ {T₁ : Type} [AddCommGroup T₁] [Module (D.nd.O i) T₁] [TopologicalSpace T₁] [IsTopologicalAddGroup T₁]
    [ContinuousConstSMul (D.nd.O i) T₁] (ρ₁ : Representation (D.nd.O i) (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) T₁)
    (w : ℕ) : Submodule (D.nd.O i) (ReciprocityTheory.Gal.H1 (resRep ρ₁ (Γn i dc w))) :=
  finiteClassesContinuousLocal i dc w (resRep ρ₁ (Γn i dc w))
section Cols
variable {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
def Ff {L : Type} [AddCommGroup L] [Module R' L] [Module (D.nd.O i) L] [SMulCommClass R' (D.nd.O i) L]
    {V : Type} [AddCommGroup V] [Module R' V] [Module (D.nd.O i) V] [Module (FractionRing (D.nd.O i)) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V] [SMulCommClass R' (FractionRing (D.nd.O i)) V]
    (iL : L →ₗ[D.nd.O i] V) (l : K.Col i dc) :
    Submodule (D.nd.O i) (H1z (resRep (uRep (D.nd.O i) (M := L) r χ) (Γn i dc (K.colIdx i dc l)))) :=
  haveI := smulComm_O i (A := R') (V := V)
  finiteClassesCocyclesMap i dc (K.colIdx i dc l) (resRep (uRep (D.nd.O i) (M := V) r χ) (Γn i dc (K.colIdx i dc l)))
    (resRep (uRep (D.nd.O i) (M := L) r χ) (Γn i dc (K.colIdx i dc l))) iL
def Hfe₁ {Pe : Type} [AddCommGroup Pe] [Module R' Pe] [Module (D.nd.O i) Pe] [SMulCommClass R' (D.nd.O i) Pe]
    (l : K.Col i dc) :
    Submodule (D.nd.O i) (H1z (resRep (uRep (D.nd.O i) (M := Pe) r χ) (Γn i dc (K.colIdx i dc l)))) :=
  finiteClassesLocalModel i dc (K.colIdx i dc l) (resRep (uRep (D.nd.O i) (M := Pe) r χ) (Γn i dc (K.colIdx i dc l)))
def HfE₂ (δO : D.nd.O i) (l : K.Col i dc) :
    Submodule (D.nd.O i)
      (H1z (Representation.trivial (D.nd.O i) ↥(Γn i dc (K.colIdx i dc l)) ↥(Ideal.span {δO}))) :=
  finiteClassesLocalModel i dc (K.colIdx i dc l) (Representation.trivial (D.nd.O i) ↥(Γn i dc (K.colIdx i dc l)) ↥(Ideal.span {δO}))
abbrev evalModO (x' : X') : Module (D.nd.O i) (Formalism.NG.EvalSp (D.nd.O i) d R' x') :=
  Module.compHom _ (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)))
end Cols
end Dict
section Cols2
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
theorem evalTower (x' : X') :
    letI := evalModO i (R' := R') x'
    IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (EvalSp (D.nd.O i) d R' x') :=
  letI := evalModO i (R' := R') x'
  ⟨fun a b v => by
    show (a • b) • v = algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) a • (b • v)
    rw [Algebra.smul_def, mul_smul]⟩
theorem evalComm (x' : X') : SMulCommClass R' (FractionRing (D.nd.O i)) (EvalSp (D.nd.O i) d R' x') :=
  ⟨fun a c v => by
    show (Formalism.NG.matEnd (FractionRing (D.nd.O i)) (FractionRing (D.nd.O i)) d (Formalism.NG.evalAt (D.nd.O i) d R' x' a))
        (c • v) = c • (Formalism.NG.matEnd (FractionRing (D.nd.O i)) (FractionRing (D.nd.O i)) d
          (Formalism.NG.evalAt (D.nd.O i) d R' x' a)) v
    exact map_smul _ c v⟩
def repE (x' : X') (n : ℕ) :
    letI := evalModO i (R' := R') x'
    Representation (D.nd.O i) ↥(Γn i dc n) (EvalSp (D.nd.O i) d R' x') :=
  letI := evalModO i (R' := R') x'
  haveI := evalTower i (R' := R') x'
  haveI := evalComm i (R' := R') x'
  haveI := smulComm_O i (A := R') (V := EvalSp (D.nd.O i) d R' x')
  resRep (uRep (D.nd.O i) (M := EvalSp (D.nd.O i) d R' x') r χ) (Γn i dc n)
def Lx (x' : X') (l : K.Col i dc) :
    Submodule (FractionRing (D.nd.O i)) (↥(Γn i dc (K.colIdx i dc l)) → EvalSp (D.nd.O i) d R' x') :=
  letI := evalModO i (R' := R') x'
  haveI := evalTower i (R' := R') x'
  fZ i dc (K.colIdx i dc l) (repE i dc r χ x' (K.colIdx i dc l))
def F0col {V : Type} [AddCommGroup V] [Module (D.nd.O i) V] [Module (FractionRing (D.nd.O i)) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V] {M : Type} [AddCommGroup M] [Module (D.nd.O i) M]
    (n : ℕ) (ρV : Representation (D.nd.O i) ↥(Γn i dc n) V) (ρM : Representation (D.nd.O i) ↥(Γn i dc n) M)
    (qV : V →ₗ[D.nd.O i] M) : Submodule (D.nd.O i) (H1z ρM) :=
  ((((fZ i dc n ρV).restrictScalars (D.nd.O i)).map (LinearMap.compLeft qV _) ⊔ coB1 ρM).comap
    (coZ1s ρM).subtype).map (Submodule.mkQ _)
def Fρ {M : Type} [AddCommGroup M] [Module (D.nd.O i) M] (what₂ : Finset ℕ)
    (ρM : ∀ n, Representation (D.nd.O i) ↥(Γn i dc n) M) (Frow Fcol : ∀ n, Submodule (D.nd.O i) (H1z (ρM n)))
    (n : ℕ) : Submodule (D.nd.O i) (H1z (ρM n)) :=
  if n ∈ what₂ then Frow n else Fcol n
def LiftCol {P Q : ∀ _ : K.Col i dc, Type} [∀ l, AddCommGroup (P l)] [∀ l, Module (D.nd.O i) (P l)]
    [∀ l, AddCommGroup (Q l)] [∀ l, Module (D.nd.O i) (Q l)]
    (Hp : ∀ l, Submodule (D.nd.O i) (P l)) (Hq : ∀ l, Submodule (D.nd.O i) (Q l))
    (g : ∀ l, P l →ₗ[D.nd.O i] Q l) (e' : ℕ → ℕ) : Prop :=
  ∀ l, Formalism.RepresentationBoundsCohomology.JL.LiftO (D.nd.l i) (Hp l) (Hq l) (g l) (e' (K.colIdx i dc l))
def UnrFin (δO : D.nd.O i)
    (uz : ∀ l : K.Col i dc,
      coZ1s (Representation.trivial (D.nd.O i) ↥(Γn i dc (K.colIdx i dc l)) ↥(Ideal.span {δO}))) : Prop :=
  ∀ l, Submodule.mkQ _ (uz l) ∈ HfE₂ i dc δO l
def jK (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (n : ℕ) : ℕ :=
  if hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i) then Br.jW D.loc D.nbr i _ hn ρ π else 0
def DimLx (j : ℕ → ℕ) (x' : X') (l : K.Col i dc) : Prop :=
  Module.rank (FractionRing (D.nd.O i))
      (↥(Lx i dc r χ x' l) ⧸ (LinearMap.range (colD (K := FractionRing (D.nd.O i)) (V := EvalSp (D.nd.O i) d R' x')
        r χ (Γn i dc (K.colIdx i dc l)))).comap (Lx i dc r χ x' l).subtype) ≤
    (j (K.colIdx i dc l) + Module.finrank (FractionRing (D.nd.O i))
      (LinearMap.ker (colD (K := FractionRing (D.nd.O i)) (V := EvalSp (D.nd.O i) d R' x')
        r χ (Γn i dc (K.colIdx i dc l)))) : ℕ)
def FinRhoAt {L : Type} [AddCommGroup L] [Module R' L] [Module (D.nd.O i) L] [SMulCommClass R' (D.nd.O i) L]
    (Ff : ∀ l : K.Col i dc, Submodule (D.nd.O i)
      (H1z (resRep (uRep (D.nd.O i) (M := L) r χ) (Γn i dc (K.colIdx i dc l)))))
    (j : ℕ → ℕ) (κ : ∀ l : K.Col i dc, Fin (j (K.colIdx i dc l)) → (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) → L)
    (κz : ∀ l : K.Col i dc, Fin (j (K.colIdx i dc l)) →
      coZ1s (resRep (uRep (D.nd.O i) (M := L) r χ) (Γn i dc (K.colIdx i dc l))))
    (l : K.Col i dc) : Prop :=
  (∀ a (g : Γn i dc (K.colIdx i dc l)), (κz l a : Γn i dc (K.colIdx i dc l) → L) g = κ l a g) ∧
    (∀ (c : D.nd.O i) z, c ≠ 0 → c • z ∈ Ff l → z ∈ Ff l) ∧
    (∀ a, Submodule.mkQ _ (κz l a) ∈ Ff l) ∧
    (∀ z ∈ Ff l, ∃ (b : Fin (j (K.colIdx i dc l)) → D.nd.O i) (c : D.nd.O i), c ≠ 0 ∧
      c • (z - ∑ a, b a • (Submodule.mkQ _ (κz l a) :
        H1z (resRep (uRep (D.nd.O i) (M := L) r χ) (Γn i dc (K.colIdx i dc l))))) = 0) ∧
    (∀ (b : Fin (j (K.colIdx i dc l)) → D.nd.O i) (c : D.nd.O i), c ≠ 0 →
      c • ∑ a, b a • (Submodule.mkQ _ (κz l a) :
        H1z (resRep (uRep (D.nd.O i) (M := L) r χ) (Γn i dc (K.colIdx i dc l)))) = 0 → b = 0)
end Cols2
section Prf
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) {n : ℕ}
  {V : Type} [AddCommGroup V] [Module (FractionRing (D.nd.O i)) V] [Module (D.nd.O i) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V]
  {W : Type} [AddCommGroup W] [Module (FractionRing (D.nd.O i)) W] [Module (D.nd.O i) W]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) W]
  {M : Type} [AddCommGroup M] [Module (D.nd.O i) M]
def OrbC (ρ : Representation (D.nd.O i) ↥(Γn i dc n) V) : Prop :=
  ∀ hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i), ∀ v : TrV (eK (D.nbr i _ hn)) V,
    Continuous fun g => repL (eK (D.nbr i _ hn)) ρ (Br.iota D.nbr i _ hn) g v
end Prf
section PrfRow
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  [TopologicalSpace (FractionRing (D.nd.O i))] [IsTopologicalAddGroup (FractionRing (D.nd.O i))]
  [ContinuousSMul (D.nd.O i) (FractionRing (D.nd.O i))] [IsDiscreteValuationRing (D.nd.O i)]
  (VT VT' : ℕ → Type)
  [∀ w, AddCommGroup (VT w)] [∀ w, Module (D.nd.O i) (VT w)] [∀ w, TopologicalSpace (VT w)]
  [∀ w, IsTopologicalAddGroup (VT w)] [∀ w, ContinuousSMul (D.nd.O i) (VT w)]
  [∀ w, Module (FractionRing (D.nd.O i)) (VT w)] [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (VT w)]
  [∀ w, AddCommGroup (VT' w)] [∀ w, Module (D.nd.O i) (VT' w)] [∀ w, TopologicalSpace (VT' w)]
  [∀ w, IsTopologicalAddGroup (VT' w)] [∀ w, ContinuousSMul (D.nd.O i) (VT' w)]
  [∀ w, Module (FractionRing (D.nd.O i)) (VT' w)] [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (VT' w)]
  (Dat : ∀ w, Formalism.RepresentationBoundsCohomology.LOC.LatData (D.nd.O i) ↥(Γn i dc w) (VT w) (VT' w))
  [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
  [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
  [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
  [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
end PrfRow
section PrfCol
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
end PrfCol
section PrfKappa
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
end PrfKappa
end Formalism.MainNotions.N.KHf


