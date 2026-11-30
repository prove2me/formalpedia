-- Prove2me | Definitions.hex_05.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElementsSelmerFormsSmallCorank
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElementsSelmerFormsSmallCorank
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:19:41.169986+00:00
-- url     : https://prove2.me/theorems/051c12b2-e2ae-4385-825d-64649ce15023
-- title:
--   Exists Elements Selmer Forms Small Corank
-- statement:
--   Definitions and structural lemmas for Exists Elements Selmer Forms Small Corank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsElementsSelmerFormsSmallCorank.lean

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlternatingFormLeftCorankLeOneStatement
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearCoefficientMapCocycles
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
namespace GlobalTheory.ChooseForms
section Linear
variable {K : Type} [Field K]
end Linear
section Abstract
variable {K : Type} [Field K] [TopologicalSpace K] [DiscreteTopology K] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] {r : ℕ}
def fm (cj : Γ →* Γ) {ρ ρ' : Representation K Γ (Fin r → K)} (x : Z1 ρ) (y : Z1 ρ') (h : Γ) : K :=
  x.1 h ⬝ᵥ y.1 h - x.1 (cj h) ⬝ᵥ y.1 (cj h)
variable {ρ : Representation K Γ (Fin r → K)}
omit [IsTopologicalGroup Γ] in
theorem val_one (x : Z1 ρ) : x.1 1 = 0 := by
  have := x.2.2 1 1
  simpa using this
def kerOn (L : Subgroup Γ) (hL : ∀ g ∈ L, ρ g = 1) (x : Z1 ρ) : Subgroup Γ where
  carrier := {u | u ∈ L ∧ x.1 u = 0}
  one_mem' := ⟨L.one_mem, val_one x⟩
  mul_mem' := fun {a b} ha hb => ⟨L.mul_mem ha.1 hb.1, by rw [x.2.2, ha.2, hb.2, map_zero, add_zero]⟩
  inv_mem' := fun {a} ha => ⟨L.inv_mem ha.1, by
    have e := x.2.2 a a⁻¹
    rw [mul_inv_cancel, val_one, ha.2, hL a ha.1, zero_add] at e
    exact e.symm⟩
variable {ρ' : Representation K Γ (Fin r → K)} (cj : Γ →* Γ) (hcj : Continuous cj) (ε : Γ → K)
  (hε : ∀ g v w, ρ g v ⬝ᵥ ρ' g w = ε g * (v ⬝ᵥ w)) (hεc : ∀ g, ε (cj g) = ε g)
  (L : Subgroup Γ) (ho : IsOpen (L : Set Γ)) (hn : L.Normal) (hc : ∀ g ∈ L, cj g ∈ L)
  (hL : ∀ g ∈ L, ρ g = 1) (hL' : ∀ g ∈ L, ρ' g = 1)
def Body (cj : Γ →* Γ) (S : Submodule K (H1 ρ)) (S' : Submodule K (H1 ρ')) {R : ℕ} (φ : Fin R → Γ) (e : ℕ) : Prop :=
  ∃ c : Fin R → K, ∀ x : Fin (e + 1) → Z1 ρ, (∀ a, (Submodule.Quotient.mk (x a) : H1 ρ) ∈ S) →
    (∀ a (y : Z1 ρ'), (Submodule.Quotient.mk y : H1 ρ') ∈ S' → ∑ b, c b * fm cj (x a) y (φ b) = 0) →
    ¬ LinearIndependent K (fun a => (Submodule.Quotient.mk (x a) : H1 ρ))
def twZ (A : (Fin r → K) →ₗ[K] (Fin r → K)) (hA : ∀ g m, A (ρ (cj g) m) = ρ' g (A m)) : Z1 ρ →ₗ[K] Z1 ρ' :=
  (cocycles1MapOfEquivariant (ρ.comp cj) ρ' A continuous_of_discreteTopology hA).comp (restrictCocycles1 ρ cj hcj)
def twH (A : (Fin r → K) →ₗ[K] (Fin r → K)) (hA : ∀ g m, A (ρ (cj g) m) = ρ' g (A m)) : H1 ρ →ₗ[K] H1 ρ' :=
  (mapH1 (ρ.comp cj) ρ' A continuous_of_discreteTopology hA).comp (resH1 ρ cj hcj)
end Abstract
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i)
open GlobalTheory.TwistDet
section Field
variable (K : Type) [Field K] [Algebra (X.O0 i) K] [TopologicalSpace K] [DiscreteTopology K]
end Field
section Transfer
variable {i} {K K' : Type} [Field K] [Algebra (X.O0 i) K] [TopologicalSpace K] [DiscreteTopology K]
  [Field K'] [Algebra (X.O0 i) K'] [TopologicalSpace K'] [DiscreteTopology K']
omit [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace K'] [DiscreteTopology K'] in
theorem red_map (f : K →ₐ[X.O0 i] K') (ρ : GE N →* GL (Fin D.R.r) (X.O0 i)) (g : GE N) (v : Fin D.R.r → K) (a : Fin D.R.r) :
    f (red i K ρ g v a) = red i K' ρ g (fun b => f (v b)) a := by
  simp [repOn, matAct, map_sum]
def mapC (f : K →ₐ[X.O0 i] K') {ρ : GE N →* GL (Fin D.R.r) (X.O0 i)} (x : Z1 (red i K ρ)) : Z1 (red i K' ρ) :=
  ⟨fun g a => f (x.1 g a),
    (continuous_of_discreteTopology (f := fun (v : Fin D.R.r → K) a => f (v a))).comp x.2.1, fun g h => funext fun a => by
      dsimp only
      rw [x.2.2, Pi.add_apply, map_add, red_map]; rfl⟩
end Transfer
end GlobalTheory.ChooseForms
end


