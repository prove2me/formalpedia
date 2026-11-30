-- Prove2me | Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:55:10.283333+00:00
-- url     : https://prove2.me/theorems/27527697-edf0-4618-917f-611edd947200
-- title:
--   H1 Map Subgroup
-- statement:
--   Definitions and structural lemmas for H1 Map Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/H1MapSubgroup.lean

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
namespace GlobalTheory.SelFun
def Tors (Λ : Type) [CommRing Λ] [IsLocalRing Λ] (B : Type) [AddCommGroup B] [Module Λ B] : Prop :=
  ∀ b : B, ∃ n : ℕ, ∀ x ∈ IsLocalRing.maximalIdeal Λ ^ n, x • b = 0
section Maps
variable {Γ O Λ : Type} [Group Γ] [CommRing O] [CommRing Λ] [Algebra O Λ] {r : ℕ} (ρ : Γ →* GL (Fin r) O) (κ : Γ →* Λˣ)
  {B B' : Type} [AddCommGroup B] [Module Λ B] [AddCommGroup B'] [Module Λ B']
theorem repOn_map (f : B →ₗ[Λ] B') (g : Γ) (m : Fin r → B) :
    f.compLeft (Fin r) (repOn ρ κ B g m) = repOn ρ κ B' g (f.compLeft (Fin r) m) := by
  funext a
  simp [repOn, matAct, map_sum, Finset.smul_sum]
variable [TopologicalSpace Γ] [TopologicalSpace B] [DiscreteTopology B] [TopologicalSpace B'] [DiscreteTopology B']
def h1Map (f : B →ₗ[Λ] B') : H1 (repOn ρ κ B) →ₗ[Λ] H1 (repOn ρ κ B') :=
  mapH1 _ _ (f.compLeft (Fin r)) continuous_of_discreteTopology (repOn_map ρ κ f)
def h1MapSubgroup (U : Subgroup Γ) (f : B →ₗ[Λ] B') :
    H1 ((repOn ρ κ B).comp U.subtype) →ₗ[Λ] H1 ((repOn ρ κ B').comp U.subtype) :=
  mapH1 _ _ (f.compLeft (Fin r)) continuous_of_discreteTopology (fun g m => repOn_map ρ κ f g.1 m)
end Maps
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i) {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (X.O0 i) Λ] (κ : GE N →* Λˣ)
  (Q : Finset (PlE D.host))
def Setup : Prop :=
  GalHyp bkP i s ∧ IsLocalHom (algebraMap (X.O0 i) Λ) ∧ Module.Finite (X.O0 i) Λ ∧
    IsOpen (κ.ker : Set (GE N)) ∧ (∀ g, ∃ n : ℕ, κ g ^ (X.l i ^ n) = 1) ∧ TrivAbove κ (X.l i) ∧
    (∀ v ∈ Q, v ∉ placesOver D.host.E (X.l i)) ∧
    ∀ v, v ∉ Q → ∀ A : ValuationSubring N.Om, IsPlaceOver A v → ∀ σ ∈ Ine (F := D.host.E) A, κ σ = 1
def SelMaps : Prop :=
  ∀ (B B' : Type) [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B]
    [AddCommGroup B'] [Module Λ B'] [TopologicalSpace B'] [DiscreteTopology B'] (f : B →ₗ[Λ] B'),
    (selOn bkP i (Tgl i s) κ B Q).map (h1Map (Tgl i s) κ f) ≤ selOn bkP i (Tgl i s) κ B' Q
def NoInv : Prop :=
  ∀ (B : Type) [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B], Tors Λ B →
    H0 (repOn (Tgl i s) κ B) = ⊥
def LocSat : Prop :=
  ∀ v ∈ placesOver D.host.E (X.l i),
  ∀ (B' B : Type) [AddCommGroup B'] [Module Λ B'] [TopologicalSpace B'] [DiscreteTopology B']
    [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B], Tors Λ B →
    ∀ f : B' →ₗ[Λ] B, Function.Injective f → ∀ y : H1 ((repOn (Tgl i s) κ B').comp (DecV N v).subtype),
      h1MapSubgroup (Tgl i s) κ (DecV N v) f y ∈ bkOn bkP i (Tgl i s) κ B v → y ∈ bkOn bkP i (Tgl i s) κ B' v
def SelLeft : Prop :=
  ∀ (B' B B'' : Type) [AddCommGroup B'] [Module Λ B'] [TopologicalSpace B'] [DiscreteTopology B']
    [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B]
    [AddCommGroup B''] [Module Λ B''] [TopologicalSpace B''] [DiscreteTopology B''], Tors Λ B → Tors Λ B'' →
    ∀ (f : B' →ₗ[Λ] B) (g : B →ₗ[Λ] B''), Function.Injective f → Function.Exact f g →
      Function.Injective (h1Map (Tgl i s) κ f) ∧
      ∀ y ∈ selOn bkP i (Tgl i s) κ B Q, h1Map (Tgl i s) κ g y = 0 →
        ∃ x ∈ selOn bkP i (Tgl i s) κ B' Q, h1Map (Tgl i s) κ f x = y
def SelColim : Prop :=
  ∀ (B : Type) [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B], Tors Λ B →
    ∀ y ∈ selOn bkP i (Tgl i s) κ B Q, ∃ B' : Submodule Λ B, B'.FG ∧
      ∃ x ∈ selOn bkP i (Tgl i s) κ B' Q, h1Map (Tgl i s) κ B'.subtype x = y
def LocCount : Prop :=
  ∀ (K : Type) [AddCommGroup K] [Module Λ K] [TopologicalSpace K] [DiscreteTopology K], IsSimpleModule Λ K →
    ∏ᶠ v ∈ placesOver D.host.E (X.l i), Nat.card (bkOn bkP i (Tgl i s) κ K v) =
      (∏ᶠ v ∈ placesOver D.host.E (X.l i), Nat.card (H0 ((repOn (Tgl i s) κ K).comp (DecV N v).subtype))) *
        Nat.card K ^ (D.R.f * D.R.r)
def SelObs : Prop :=
  ∀ (K B B'' : Type) [AddCommGroup K] [Module Λ K] [TopologicalSpace K] [DiscreteTopology K]
    [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B]
    [AddCommGroup B''] [Module Λ B''] [TopologicalSpace B''] [DiscreteTopology B''], IsSimpleModule Λ K → Tors Λ B →
    ∀ (f : K →ₗ[Λ] B) (g : B →ₗ[Λ] B''), Function.Injective f → Function.Exact f g → Function.Surjective g →
      Finite (selOn bkP i (Tgl i s) κ K Q) ∧
      Finite (↥(selOn bkP i (Tgl i s) κ B'' Q) ⧸ ((selOn bkP i (Tgl i s) κ B Q).map (h1Map (Tgl i s) κ g)).comap
        (selOn bkP i (Tgl i s) κ B'' Q).subtype) ∧
      Nat.card (↥(selOn bkP i (Tgl i s) κ B'' Q) ⧸ ((selOn bkP i (Tgl i s) κ B Q).map (h1Map (Tgl i s) κ g)).comap
        (selOn bkP i (Tgl i s) κ B'' Q).subtype) ≤ Nat.card (selOn bkP i (Tgl i s) κ K Q)
open CategoryTheory in

def KernelRep : Prop :=
  ∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
    [Finite (IsLocalRing.ResidueField Λ)] (F : ModuleCat.{0} Λ ⥤ ModuleCat.{0} Λ) [F.Additive] [F.Linear Λ],
    (∀ (B' B B'' : ModuleCat.{0} Λ), Tors Λ B → Tors Λ B'' → ∀ (f : B' ⟶ B) (g : B ⟶ B''), Function.Injective f.hom →
      Function.Exact f.hom g.hom → Function.Injective (F.map f).hom ∧ Function.Exact (F.map f).hom (F.map g).hom) →
    (∀ B : ModuleCat.{0} Λ, Tors Λ B → ∀ y : F.obj B, ∃ B' : Submodule Λ B, B'.FG ∧
      y ∈ LinearMap.range (F.map (ModuleCat.ofHom B'.subtype)).hom) →
    (∀ (K B B'' : ModuleCat.{0} Λ), IsSimpleModule Λ K → Tors Λ B → ∀ (f : K ⟶ B) (g : B ⟶ B''),
      Function.Injective f.hom → Function.Exact f.hom g.hom → Function.Surjective g.hom →
      Finite (F.obj K) ∧ Finite (F.obj B'' ⧸ LinearMap.range (F.map g).hom) ∧
        Nat.card (F.obj B'' ⧸ LinearMap.range (F.map g).hom) ≤ Nat.card (F.obj K)) →
    ∃ (a : ℕ) (Φ : Matrix (Fin a) (Fin a) Λ), (∀ b c, ¬ IsUnit (Φ b c)) ∧
      ∃ e : ∀ B : ModuleCat.{0} Λ, Tors Λ B → (↥(LinearMap.ker (matAct (M := B) Φ)) ≃ₗ[Λ] F.obj B),
        ∀ (B B' : ModuleCat.{0} Λ) (hB : Tors Λ B) (hB' : Tors Λ B') (f : B ⟶ B')
          (x : ↥(LinearMap.ker (matAct (M := B) Φ))) (x' : ↥(LinearMap.ker (matAct (M := B') Φ))),
          (∀ c, x'.1 c = f.hom (x.1 c)) → e B' hB' x' = (F.map f).hom (e B hB x)
end GlobalTheory.SelFun


