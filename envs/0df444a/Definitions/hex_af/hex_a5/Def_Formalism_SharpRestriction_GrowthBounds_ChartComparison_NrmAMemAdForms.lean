-- Prove2me | Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:52:23.103316+00:00
-- url     : https://prove2.me/theorems/afa56d9f-cdfa-50ed-947d-d85c7d621a7a
-- title:
--   Nrm AMem Ad Forms
-- statement:
--   Definitions and structural lemmas for Nrm AMem Ad Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
namespace Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau]
structure DetTw (S : StepLevel F E σ J T f bad) (emb : Tau → E →+* ℂ) (c : ℤ) where
  ch : UPts σ J (FiniteAdeleRing (𝓞 F) F) →* ℂˣ

  ch_rat : ∀ (γ : GL (Fin n) E), γ ∈ UJ (σ : E →+* E) J → ∀ x : UPts σ J (FiniteAdeleRing (𝓞 F) F),
    x.1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ →
    (ch x : ℂ) * ∏ τ, (emb τ (γ : Matrix (Fin n) (Fin n) E).det) ^ c = 1

  ch_U : ∀ x : UPts σ J (FiniteAdeleRing (𝓞 F) F), x.1 ∈ S.U → ch x = 1
def detF {G : Tau → Matrix (Fin n) (Fin n) ℂ} (c : ℤ) (z : Frames G) : ℂ := ∏ τ, (z.1 τ).det ^ c
theorem detF_ne {G : Tau → Matrix (Fin n) (Fin n) ℂ} (c : ℤ) (z : Frames G) : detF c z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ (z.2 τ).ne_zero
def scaleE {α β : Type} (a : α → β → ℂ) (ha : ∀ x z, a x z ≠ 0) : (α → β → ℂ) ≃ₗ[ℂ] (α → β → ℂ) where
  toFun g := fun x z => a x z * g x z
  invFun g := fun x z => (a x z)⁻¹ * g x z
  map_add' g g' := by funext x z; simp [mul_add]
  map_smul' r g := by funext x z; simp; ring
  left_inv g := by funext x z; simp [ha x z]
  right_inv g := by funext x z; simp [ha x z]
variable {S : StepLevel F E σ J T f bad} {emb : Tau → E →+* ℂ} {c : ℤ}
def DetTw.fac (X : DetTw S emb c) (x : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (z : Frames (gramC J emb)) : ℂ :=
  (X.ch x : ℂ) * detF c z
theorem DetTw.fac_ne (X : DetTw S emb c) (x : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (z : Frames (gramC J emb)) :
    X.fac x z ≠ 0 := mul_ne_zero (Units.ne_zero _) (detF_ne c z)
def nrmA (X : DetTw S emb c) :
    (UPts σ J (FiniteAdeleRing (𝓞 F) F) → Frames (gramC J emb) → ℂ) ≃ₗ[ℂ]
      (UPts σ J (FiniteAdeleRing (𝓞 F) F) → Frames (gramC J emb) → ℂ) :=
  scaleE X.fac X.fac_ne
def nrm (X : DetTw S emb c) {cls : Type} (yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F)) :
    (cls → Frames (gramC J emb) → ℂ) ≃ₗ[ℂ] (cls → Frames (gramC J emb) → ℂ) :=
  scaleE (fun cl z => X.fac (yc cl) z) (fun cl z => X.fac_ne (yc cl) z)
end Gen
section Rec
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P)
def cTw (D : D7) (i : ℕ) : ℤ := ((i * (D.R.t + 1) / 2 : ℕ) : ℤ)
variable {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))} {i : ℕ} {hi : i ≤ D.R.m} (eY : C.Y i ≃ Fr D i hi)
  {okW : D.what₂.places.Pl → Prop} {Ch : Type} (chOf : C.cls i → Ch)
  {lat : C.cls i → Submodule (𝓞 D.host.E) (Fin (D.R.N i) → D.host.E)}
  (K : ∀ β : Ch, LevelChart D T bad i hi (fun c : {c // chOf c = β} => C.stab i c.1) (fun c => lat c.1))
def embCh (β : Ch) : (M.lat i).V →ₛₗ[D.what₂.embLL] ({c // chOf c = β} → Fr D i hi → ℂ) where
  toFun x := fun cl z => M.emb i x cl.1 (eY.symm z)
  map_add' x y := by funext cl z; rw [map_add]; rfl
  map_smul' a x := by funext cl z; rw [LinearMap.map_smulₛₗ]; rfl
def embN (β : Ch) (X : DetTw (K β).lev (embT D) (cTw D i)) :
    (M.lat i).V →ₛₗ[D.what₂.embLL] ({c // chOf c = β} → Fr D i hi → ℂ) :=
  ((nrm X (K β).y).toLinearMap).comp (embCh M eY chOf β)
variable {M eY chOf K}
end Rec
section ChiD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))} {i : ℕ} {hi : i ≤ D.R.m}
structure DetTie (S : StepLevel D.host.F D.host.E (sigD D) (gramN D i hi) T D.R.f bad) where
  dt : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) →* D.Dt
  dt_rat : ∀ (γ : GL (Fin (D.R.N i)) D.host.E), γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi) →
    ∀ x : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F),
    x.1 = bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ →
    ∃ z : unitary D.host.E, (z : D.host.E) = (γ : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E).det ∧ dt x = D.e1Dt z
  dt_U : ∀ x : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F), x.1 ∈ S.U → dt x ∈ D.UO
def DetTw.ofChiD {S : StepLevel D.host.F D.host.E (sigD D) (gramN D i hi) T D.R.f bad} (Y : DetTie S) (c : ℤ) :
    DetTw S (embT D) c where
  ch := (zpowGroupHom c).comp (D.chiD.comp Y.dt)
  ch_rat := by
    intro γ hγ x hx
    obtain ⟨z, hz, hd⟩ := Y.dt_rat γ hγ x hx
    show (((D.chiD (Y.dt x)) ^ c : ℂˣ) : ℂ) * _ = 1
    rw [hd, Units.val_zpow_eq_zpow_val, D.rest_detCharacter_on_unitary_eq z, ← hz, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun τ _ => ?_
    have hne : embT D τ (z : D.host.E) ≠ 0 := by
      have hu : IsUnit (z : D.host.E) := (Unitary.toUnits z).isUnit
      exact (hu.map (embT D τ)).ne_zero
    show ((embT D τ (z : D.host.E))⁻¹) ^ c * (embT D τ (z : D.host.E)) ^ c = 1
    rw [_root_.inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ hne)]
  ch_U := by
    intro x hx
    show (D.chiD (Y.dt x)) ^ c = 1
    rw [D.chiD_UO _ (Y.dt_U x hx), _root_.one_zpow]
end ChiD
end Formalism.MainNotions.G.CmpJ
end


