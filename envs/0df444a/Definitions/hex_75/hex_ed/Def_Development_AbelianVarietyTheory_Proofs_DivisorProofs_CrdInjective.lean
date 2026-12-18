-- Prove2me | Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:04:36.112709+00:00
-- url     : https://prove2.me/theorems/75edf4e1-38d1-5815-9e84-c1de6a150b32
-- title:
--   Crd Injective
-- statement:
--   Definitions and structural lemmas for Crd Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrdInjective.lean

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMapMemLocalSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
namespace GlobalTheory.ChainDesc
section Crd
variable {X : Scheme.{0}} {h : ℕ} {E : X.Modules} (ι : E ⟶ freeModule X (Fin h))
def crd (W : X.Opens) : Γ(E, W) →ₗ[Γ(X, W)] (Fin h → Γ(X, W)) :=
  (GlobalTheory.LatGlue.coords X h W).toLinearMap ∘ₗ appLinear ι W
abbrev latOf (W : X.Opens) : Submodule Γ(X, W) (Fin h → Γ(X, W)) := LinearMap.range (crd ι W)
end Crd
section Loc
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
  {h : ℕ}
def IsQuot (M : Λ →+* Matrix (Fin h) (Fin h) ℤ) {E : B.X.Modules} (ι : E ⟶ freeModule B.X (Fin h))
    (N : ∀ W : B.X.Opens, Submodule Γ(B.X, W) (Fin h → Γ(B.X, W))) (Q : AM B Λ) (t : E ⟶ Q.V) : Prop :=
  Q.V.IsQuasicoherent ∧ ∀ W : B.X.Opens, IsAffineOpen W → Function.Surjective (t.app W) ∧
    (∀ s, t.app W s = 0 ↔ crd ι W s ∈ N W) ∧
    ∀ (a : Λ) (s s' : Γ(E, W)), crd ι W s' = mv (RingHom.id _) (M a) (crd ι W s) →
      (Q.ρ a : Q.V ⟶ Q.V).app W (t.app W s) = t.app W s'
abbrev baseOn (h : ℕ) (π : Γ(B.X, ⊤)) (W : B.X.Opens) : Submodule Γ(B.X, W) (Fin h → Γ(B.X, W)) :=
  baseOf (resG B.X le_top π) h
abbrev ChainOn (p h o : ℕ) (Lie Om : AM B Λ) (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)) (W : B.X.Opens) : Type :=
  RChain p Γ(B.X, W) h o (resG B.X le_top π) (fun n => resG B.X le_top (γ n)) Γ(Lie.V, W) Γ(Om.V, W)
variable {p o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)}
def Fits {E : ℕ → B.X.Modules} (ι : ∀ n, E n ⟶ freeModule B.X (Fin h)) {W : B.X.Opens}
    (D : ChainOn p h o Lie Om π γ W) : Prop := ∀ n ≤ o, D.L n = latOf (ι n) W
def ResMap {W W' : B.X.Opens} (hle : W' ≤ W) (D : ChainOn p h o Lie Om π γ W) (D' : ChainOn p h o Lie Om π γ W') : Prop :=
  D.Map D' (resG B.X hle) 1 (resM Lie.V hle) (resM Om.V hle)
def IsLoc (M : Λ →+* Matrix (Fin h) (Fin h) ℤ) {E : ℕ → B.X.Modules} (ι : ∀ n, E n ⟶ freeModule B.X (Fin h)) {I : Type}
    (V : I → B.X.Opens) (D : ∀ i, ChainOn p h o Lie Om π γ (V i)) : Prop :=
  (∀ i, IsAffineOpen (V i)) ∧ (∀ x : B.X, ∃ i, x ∈ V i) ∧ (∀ i k, IsAffineOpen (V i ⊓ V k)) ∧
  (∀ n, GlobalTheory.VB.IsVB (E n) h ∧ Mono (ι n)) ∧ (∀ i, Fits ι (D i)) ∧
  (∀ i k, ∃ D' : ChainOn p h o Lie Om π γ (V i ⊓ V k), Fits ι D' ∧ ResMap inf_le_left (D i) D' ∧
    ResMap inf_le_right (D k) D') ∧
  ∀ (i : I) (a : Λ), (D i).Map (D i) (RingHom.id _) (M a) ((Lie.ρ a : Lie.V ⟶ Lie.V).app _) ((Om.ρ a : Om.V ⟶ Om.V).app _)
def JOn {E : B.X.Modules} (ι : E ⟶ freeModule B.X (Fin h)) {W : B.X.Opens} (D : ChainOn p h o Lie Om π γ W)
    {Q : B.X.Modules} (t : E ⟶ Q) (j : Lie.V ⟶ Q) : Prop :=
  ∀ (s : Γ(Lie.V, W)) (x : Γ(E, W)) (y : D.L 0), y.1 = crd ι W x → D.j s = Submodule.Quotient.mk y →
    j.app W s = t.app W x
def ROn {E : B.X.Modules} (ι : E ⟶ freeModule B.X (Fin h)) {W : B.X.Opens} (D : ChainOn p h o Lie Om π γ W)
    {Q : B.X.Modules} (t : E ⟶ Q) (ρ : Om.V ⟶ Q) : Prop :=
  ∀ (s : Γ(Om.V, W)) (x : Γ(E, W)) (y : D.L 0), y.1 = crd ι W x →
    D.ρ s = Submodule.Quotient.mk (Submodule.Quotient.mk y) → ρ.app W s = t.app W x
end Loc
section Cover
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B B' : Vert.Model O} {Λ : Type} [CommRing Λ]
def IsCov (f : Vert.Model.Hom B' B) (g : ∀ U : AffOp B.X, Γ(B'.X, f.f ⁻¹ᵁ U.1) →+* U.Bp) : Prop :=
  GlobalTheory.IsNormalScheme B'.X ∧ IsFinite f.f ∧ (∀ U, Function.Injective (g U)) ∧
  (∀ (U : AffOp B.X) (a : Γ(B.X, U.1)), g U ((f.f.app U.1).hom a) = algebraMap Γ(B.X, U.1) U.Bp a) ∧
  ∀ (U U' : AffOp B.X) (hle : U'.1 ≤ U.1) (a : Γ(B'.X, f.f ⁻¹ᵁ U.1)),
    g U' ((B'.X.presheaf.map (homOfLE (f.f.preimage_mono hle)).op).hom a) = AffOp.res hle (g U a)
variable {p h o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)} (C : ChainsBp p h o Lie Om π γ)
  (f : Vert.Model.Hom B' B) (g : ∀ U : AffOp B.X, Γ(B'.X, f.f ⁻¹ᵁ U.1) →+* U.Bp)
abbrev ChainUp (p h o : ℕ) (Lie Om : AM B Λ) (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)) (f : Vert.Model.Hom B' B)
    (W : B'.X.Opens) : Type :=
  ChainOn p h o ((pullA f.f).obj Lie) ((pullA f.f).obj Om) (f.f.appTop π) (fun n => f.f.appTop (γ n)) W
def IsLatOf {E : ℕ → B'.X.Modules} (ι : ∀ n, E n ⟶ freeModule B'.X (Fin h)) : Prop :=
  ∀ n, GlobalTheory.VB.IsVB (E n) h ∧ Mono (ι n) ∧ ∀ U : AffOp B.X,
    latOf (ι n) (f.f ⁻¹ᵁ U.1) = ((C U).L (min n o)).comap (piMap (g U) (Fin h)) ∧
    (C U).L (min n o) = Submodule.span U.Bp (piMap (g U) (Fin h) '' (latOf (ι n) (f.f ⁻¹ᵁ U.1) : Set _))
def IsDown (U : AffOp B.X) (S : Set (Γ(Om.V, U.1) × (C U).L 0)) (D : ChainUp p h o Lie Om π γ f (f.f ⁻¹ᵁ U.1)) : Prop :=
  ∃ (l : Γ((Scheme.Modules.pullback f.f).obj Lie.V, f.f ⁻¹ᵁ U.1) →ₛₗ[g U] SecBp Lie.V U)
    (m : Γ((Scheme.Modules.pullback f.f).obj Om.V, f.f ⁻¹ᵁ U.1) →ₛₗ[g U] SecBp Om.V U),
    (∀ s, l (pullbackSections f.f Lie.V le_rfl s) = 1 ⊗ₜ s) ∧ (∀ s, m (pullbackSections f.f Om.V le_rfl s) = 1 ⊗ₜ s) ∧
    D.Map (C U) (g U) 1 l m ∧ (∀ n ≤ o, ∀ x, x ∈ D.L n ↔ piMap (g U) (Fin h) x ∈ (C U).L n) ∧
    (∀ n, o < n → D.L n = baseOn h (f.f.appTop π) (f.f ⁻¹ᵁ U.1)) ∧
    (∀ s ∈ S, ∃ x : D.L 0, piMap (g U) (Fin h) x.1 = s.2.1 ∧
      D.ρ (pullbackSections f.f Om.V le_rfl s.1) = Submodule.Quotient.mk (Submodule.Quotient.mk x)) ∧
    (∀ x, cstBp U π ∣ g U x → resG B'.X le_top (f.f.appTop π) ∣ x) ∧
    ∀ y, l y ∈ (p : U.Bp) • (⊤ : Submodule U.Bp (SecBp Lie.V U)) → y ∈ (p : Γ(B'.X, f.f ⁻¹ᵁ U.1)) •
      (⊤ : Submodule Γ(B'.X, f.f ⁻¹ᵁ U.1) Γ((Scheme.Modules.pullback f.f).obj Lie.V, f.f ⁻¹ᵁ U.1))
variable {C f g}
variable (C f g)
def JUp (U : AffOp B.X) {E : B'.X.Modules} (ι : E ⟶ freeModule B'.X (Fin h)) {Q : B'.X.Modules} (t : E ⟶ Q)
    (j : (Scheme.Modules.pullback f.f).obj Lie.V ⟶ Q) : Prop :=
  ∀ s : Γ(Lie.V, U.1), ∃ (x : Γ(E, f.f ⁻¹ᵁ U.1)) (y : (C U).L 0), y.1 = piMap (g U) (Fin h) (crd ι _ x) ∧
    (C U).j (1 ⊗ₜ s) = Submodule.Quotient.mk y ∧ j.app _ (pullbackSections f.f Lie.V le_rfl s) = t.app _ x
def RUp (U : AffOp B.X) {E : B'.X.Modules} (ι : E ⟶ freeModule B'.X (Fin h)) {Q : B'.X.Modules} (t : E ⟶ Q)
    (ρ : (Scheme.Modules.pullback f.f).obj Om.V ⟶ Q) : Prop :=
  ∀ s : Γ(Om.V, U.1), ∃ (x : Γ(E, f.f ⁻¹ᵁ U.1)) (y : (C U).L 0), y.1 = piMap (g U) (Fin h) (crd ι _ x) ∧
    (C U).ρ (1 ⊗ₜ s) = Submodule.Quotient.mk (Submodule.Quotient.mk y) ∧
      ρ.app _ (pullbackSections f.f Om.V le_rfl s) = t.app _ x
end Cover
end GlobalTheory.ChainDesc
end


