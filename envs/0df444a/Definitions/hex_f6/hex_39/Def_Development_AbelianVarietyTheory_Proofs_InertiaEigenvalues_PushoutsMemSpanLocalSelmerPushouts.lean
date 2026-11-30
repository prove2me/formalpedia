-- Prove2me | Definitions.hex_f6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PushoutsMemSpanLocalSelmerPushouts
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PushoutsMemSpanLocalSelmerPushouts
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:45:10.772656+00:00
-- url     : https://prove2.me/theorems/f63908e8-340b-4884-a7bf-4404b5e69689
-- title:
--   Pushouts Mem Span Local Selmer Pushouts
-- statement:
--   Definitions and structural lemmas for Pushouts Mem Span Local Selmer Pushouts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PushoutsMemSpanLocalSelmerPushouts.lean

import Mathlib
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_6a.hex_68.Thm_Formalism_MainNotions_N_sumRho_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_c8.hex_26.Thm_GlobalTheory_Pass_goodO_ringOfIntegers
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
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.Pass.LocPush
open GlobalTheory.Pass.LocDirect
variable {D : D7} (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
instance eOsurj : RingHomSurjective (D.nbr i w hw).eO.toRingHom := ⟨(D.nbr i w hw).eO.surjective⟩
theorem toLLv_add {a n : ℕ} (u v : Fin a → Fin n → KK D.nd i) :
    toLLv i w hw (u + v) = toLLv i w hw u + toLLv i w hw v := by
  funext j m; simp [toLLv]
theorem toLLv_smul {a n : ℕ} (c : D.nd.O i) (u : Fin a → Fin n → KK D.nd i) :
    toLLv i w hw (c • u) = (D.nbr i w hw).eO c • toLLv i w hw u := by
  funext j m
  simp only [toLLv, Pi.smul_apply, Algebra.smul_def, map_mul, Br.toLLK_alg]
theorem toLLv_inj {a n : ℕ} : Function.Injective (toLLv (D := D) i w hw (a := a) (n := n)) := by
  intro u v h
  funext j m
  exact (Br.toLLK (D.nbr i w hw)).injective (congrFun (congrFun h j) m)
section Lat
variable {a : ℕ} (x : Fin a → D.nd.X i)
  (hc : ∀ j, Continuous fun g => Br.loc D.nbr i w hw (rTwO D.nd i r (x j)) g)
  (Y : Submodule (D.nd.O i) (Fin a → Fin D.R.nV → KK D.nd i))
  (hst : ∀ γ : GE D.nd, ∀ y ∈ Y,
    (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (y j)) ∈ Y)
def toX : ↥Y →ₛₗ[(D.nbr i w hw).eO.toRingHom] (Xgrep i w hw r x hc Y hst).V where
  toFun y := (⟨toLLv i w hw y.1, Submodule.subset_span ⟨y.1, y.2, rfl⟩⟩ : ↥(XV i w hw Y))
  map_add' u v := Subtype.ext (toLLv_add i w hw u.1 v.1)
  map_smul' c u := Subtype.ext (toLLv_smul i w hw c u.1)
theorem toX_inj : Function.Injective (toX i w hw r x hc Y hst) := fun u v h =>
  Subtype.ext (toLLv_inj i w hw (congrArg (fun z : ↥(XV i w hw Y) => (z : Fin a → Fin D.R.nV → Br.LL D.nbr i w hw)) h))
theorem rho_toX (g : Br.G D.nbr i w hw) (y : ↥Y) :
    (Xgrep i w hw r x hc Y hst).ρ g (toX i w hw r x hc Y hst y) =
      toX i w hw r x hc Y hst ⟨_, hst ((Br.iota D.nbr i w hw g : Gw D.nd w) : GE D.nd) y.1 y.2⟩ := by
  apply Subtype.ext
  funext j
  change sumRho (fun j : Fin a => fam i w hw r (x j)) id g (toLLv i w hw y.1) j = _
  rw [sumRho_apply]
  exact loc_mulVec i w hw (rTwO D.nd i r (x j)) g (y.1 j)
end Lat
section Lat2
variable {a : ℕ} (x : Fin a → D.nd.X i)
  (hc : ∀ j, Continuous fun g => Br.loc D.nbr i w hw (rTwO D.nd i r (x j)) g)
  (Y : Submodule (D.nd.O i) (Fin a → Fin D.R.nV → KK D.nd i))
  (hst : ∀ γ : GE D.nd, ∀ y ∈ Y,
    (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (y j)) ∈ Y)
theorem noZero : NoZeroSMulDivisors (Br.OLL D.nbr i w hw) (Xgrep i w hw r x hc Y hst).V := by
  refine ⟨fun {c v} h => ?_⟩
  by_cases hc0 : c = 0
  · exact Or.inl hc0
  right
  apply Subtype.ext
  funext j m
  have h2 := congrFun (congrFun (congrArg (fun z : ↥(XV i w hw Y) => z.1) h) j) m
  change c • (show ↥(XV i w hw Y) from v).1 j m = 0 at h2
  change (show ↥(XV i w hw Y) from v).1 j m = 0
  rw [Subalgebra.smul_def, smul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left (fun h0 => hc0 (Subtype.ext h0))
theorem range_fg (hY : Y.FG) : (LinearMap.range (toX i w hw r x hc Y hst)).FG := by
  rw [LinearMap.range_eq_map]
  exact ((Submodule.fg_top Y).2 hY).map _
def latY (hY : Y.FG) : Lattice (O := Br.OLL D.nbr i w hw) (Xgrep i w hw r x hc Y hst).ρ where
  T := LinearMap.range (toX i w hw r x hc Y hst)
  stable g := by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, (rho_toX i w hw r x hc Y hst g y).symm⟩
  fg := range_fg i w hw r x hc Y hst hY
  free := by
    obtain ⟨hO, hD, -⟩ := (goodO_ringOfIntegers (D.nd.l i) (D.nbr i w hw).LL).1
    haveI := hD.toIsPrincipalIdealRing
    haveI := noZero i w hw r x hc Y hst
    haveI : Module.Finite (Br.OLL D.nbr i w hw) ↥(LinearMap.range (toX i w hw r x hc Y hst)) :=
      Module.Finite.iff_fg.2 (range_fg i w hw r x hc Y hst hY)
    exact Module.free_of_finite_type_torsion_free'
  span := by
    change Submodule.span (Br.LL D.nbr i w hw) (show Set ↥(XV i w hw Y) from (LinearMap.range (toX i w hw r x hc Y hst) : Set (Xgrep i w hw r x hc Y hst).V)) = ⊤
    apply Submodule.map_injective_of_injective (XV i w hw Y).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    conv_rhs => rw [XV]
    congr 1
    ext u
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
end Lat2
instance eOinv : RingHomInvPair (D.nbr i w hw).eO.toRingHom (D.nbr i w hw).eO.symm.toRingHom :=
  ⟨by ext; simp, by ext; simp⟩
instance eOinv' : RingHomInvPair (D.nbr i w hw).eO.symm.toRingHom (D.nbr i w hw).eO.toRingHom :=
  ⟨by ext; simp, by ext; simp⟩
section Phi
variable {a : ℕ} (x : Fin a → D.nd.X i)
  (hc : ∀ j, Continuous fun g => Br.loc D.nbr i w hw (rTwO D.nd i r (x j)) g)
  (Y : Submodule (D.nd.O i) (Fin a → Fin D.R.nV → KK D.nd i))
  (hst : ∀ γ : GE D.nd, ∀ y ∈ Y,
    (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (y j)) ∈ Y)
  (hY : Y.FG) {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (hM : Continuous fun g => M g)
def eY : ↥Y ≃ₛₗ[(D.nbr i w hw).eO.toRingHom] ↥(LinearMap.range (toX i w hw r x hc Y hst)) :=
  LinearEquiv.ofInjective _ (toX_inj i w hw r x hc Y hst)
def phiY (φ : ↥Y →ₗ[D.nd.O i] KOG (D.nd.O i) k) :
    ↥(latY i w hw r x hc Y hst hY).T →ₗ[Br.OLL D.nbr i w hw]
      ((ModuleGaloisRepresentation i w hw M hM).V ⧸ (Br.locLat D.nbr i w hw M).T) :=
  ((Br.phi (D.nbr i w hw) k).comp φ).comp (eY i w hw r x hc Y hst).symm.toLinearMap
end Phi
section Coc
variable {a : ℕ} (x : Fin a → D.nd.X i)
  (hc : ∀ j, Continuous fun g => Br.loc D.nbr i w hw (rTwO D.nd i r (x j)) g)
  (Y : Submodule (D.nd.O i) (Fin a → Fin D.R.nV → KK D.nd i))
  (hst : ∀ γ : GE D.nd, ∀ y ∈ Y,
    (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (y j)) ∈ Y)
  (E : Fin a → Fin D.R.nV → KK D.nd i)
  (hE : ∀ γ : GE D.nd, (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (E j) - E j) ∈ Y)
def cocY (g : Br.G D.nbr i w hw) : (Xgrep i w hw r x hc Y hst).V :=
  toX i w hw r x hc Y hst ⟨_, hE ((Br.iota D.nbr i w hw g : Gw D.nd w) : GE D.nd)⟩
end Coc
section Crys
variable {a : ℕ} (x : Fin a → D.nd.X i)
  (hc : ∀ j, Continuous fun g => Br.loc D.nbr i w hw (rTwO D.nd i r (x j)) g)
variable (Y : Submodule (D.nd.O i) (Fin a → Fin D.R.nV → KK D.nd i))
  (hst : ∀ γ : GE D.nd, ∀ y ∈ Y,
    (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (y j)) ∈ Y)
  (E : Fin a → Fin D.R.nV → KK D.nd i)
  (hE : ∀ γ : GE D.nd, (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (E j) - E j) ∈ Y)
end Crys
end GlobalTheory.Pass.LocPush


