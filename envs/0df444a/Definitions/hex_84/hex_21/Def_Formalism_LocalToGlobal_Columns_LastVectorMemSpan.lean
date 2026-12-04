-- Prove2me | Definitions.hex_84.hex_21.Def_Formalism_LocalToGlobal_Columns_LastVectorMemSpan
-- name    : Formalism_LocalToGlobal_Columns_LastVectorMemSpan
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:04:44.712276+00:00
-- url     : https://prove2.me/theorems/8421ac81-6929-558a-bb36-aea36be5acd2
-- title:
--   Last Vector Mem Span
-- statement:
--   Definitions and structural lemmas for Last Vector Mem Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LastVectorMemSpan.lean

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_e8.hex_4e.Def_Formalism_LocalToGlobal_HermitianForms_BothLemmas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4a.hex_86.Thm_Formalism_L2_Col_hxPr_eq
import Theorems.hex_87.hex_5f.Thm_Formalism_L2_Forms_reGL_rfl
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Mat
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
theorem hq_toGLb_mulVec {n : ℕ} (b : Basis (Fin n) E V) (γ : V ≃ₗ[E] V) (x : V) :
    ((Formalism.L2.Herm.toGLb b γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ b.equivFun x = b.equivFun (γ x) :=
  LinearMap.toMatrix_mulVec_repr b b (γ : V →ₗ[E] V) x
def hqCrd {n N : ℕ} (b : Basis (Fin n) E V) (h : n = N) : V ≃ₗ[E] (Fin N → E) :=
  b.equivFun.trans (LinearEquiv.funCongrLeft E E (finCongr h).symm)
theorem hq_reGL_mulVec {n N : ℕ} (b : Basis (Fin n) E V) (h : n = N) (γ : V ≃ₗ[E] V) (x : V) :
    ((Formalism.L2.Forms.reGL h E (Formalism.L2.Herm.toGLb b γ) : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ hqCrd b h x = hqCrd b h (γ x) := by
  subst h
  rw [Formalism.L2.Forms.reGL_rfl]
  exact hq_toGLb_mulVec b γ x
def hqLin {n N : ℕ} (b : Basis (Fin n) E V) (h : n = N) (g : GL (Fin N) E) : V ≃ₗ[E] V :=
  (Formalism.L2.Herm.toGLb b).symm ((Formalism.L2.Forms.reGL h E).symm g)
theorem hqLin_re {n N : ℕ} (b : Basis (Fin n) E V) (h : n = N) (g : GL (Fin N) E) :
    Formalism.L2.Forms.reGL h E (Formalism.L2.Herm.toGLb b (hqLin b h g)) = g := by
  unfold hqLin
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
theorem hqLin_crd {n N : ℕ} (b : Basis (Fin n) E V) (h : n = N) (g : GL (Fin N) E) (x : V) :
    hqCrd b h (hqLin b h g x) = (g : Matrix (Fin N) (Fin N) E) *ᵥ hqCrd b h x := by
  have := hq_reGL_mulVec b h (hqLin b h g) x
  rw [hqLin_re] at this
  exact this.symm
end Mat
section Form
variable {A n : Type} [CommRing A] [Fintype n] [DecidableEq n]
theorem hq_hform_dot (σ : A →+* A) (J : Matrix n n A) (x y : n → A) : hform σ J x y = (σ ∘ x) ⬝ᵥ (J *ᵥ y) := by
  simp only [hform, dotProduct, mulVec, Function.comp, Finset.mul_sum, mul_assoc]
theorem hq_hform_UJ (σ : A →+* A) (J : Matrix n n A) (g : GL n A) (hg : g ∈ UJ σ J) (x y : n → A) :
    hform σ J ((g : Matrix n n A) *ᵥ x) ((g : Matrix n n A) *ᵥ y) = hform σ J x y := by
  have hτ : σ ∘ ((g : Matrix n n A) *ᵥ x) = (g : Matrix n n A).map σ *ᵥ (σ ∘ x) := by
    funext i
    exact RingHom.map_mulVec σ (g : Matrix n n A) x i
  have hg' : cT σ (g : Matrix n n A) * J * (g : Matrix n n A) = J := hg
  rw [hq_hform_dot, hq_hform_dot, hτ, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  show _ ⬝ᵥ ((cT σ (g : Matrix n n A) * J * (g : Matrix n n A)) *ᵥ y) = _
  rw [hg']
end Form
variable {D : ColRec}
theorem hq_crdN (i : ℕ) (hi : i ≤ D.R.m) : CF.crdN D i hi = hqCrd (D.sp.X i).frame (CF.rankN D i hi) := rfl
def hqG (i : ℕ) (hi : i ≤ D.R.m) (g : UJ (CF.sigD D : D.host.E →+* D.host.E) (CF.gramN D i hi)) : CH.GX D i :=
  ⟨hqLin (D.sp.X i).frame (CF.rankN D i hi) g.1, fun x y => by
    rw [hx_hform i hi, hx_hform i hi, hq_crdN, hqLin_crd, hqLin_crd]
    exact hq_hform_UJ _ _ g.1 g.2 _ _⟩
theorem hqG_crd (i : ℕ) (hi : i ≤ D.R.m) (g : UJ (CF.sigD D : D.host.E →+* D.host.E) (CF.gramN D i hi)) (x : (D.sp.X i).V) :
    CF.crdN D i hi ((hqG i hi g).1 x) = (g.1 : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) *ᵥ CF.crdN D i hi x :=
  hqLin_crd _ _ g.1 x
theorem hqG_gmap (i : ℕ) (hi : i ≤ D.R.m) (g : UJ (CF.sigD D : D.host.E →+* D.host.E) (CF.gramN D i hi))
    (L : Submodule (𝓞 D.host.E) (D.sp.X i).V) :
    (gmap (hqG i hi g).1 L).map
        ((CF.crdN D i hi : (D.sp.X i).V →ₗ[D.host.E] (Fin (D.R.N i) → D.host.E)).restrictScalars (𝓞 D.host.E)) =
      Formalism.L2.Forms.mulLat (g.1 : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) (L.map
        ((CF.crdN D i hi : (D.sp.X i).V →ₗ[D.host.E] (Fin (D.R.N i) → D.host.E)).restrictScalars (𝓞 D.host.E))) := by
  unfold gmap Formalism.L2.Forms.mulLat
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  exact hqG_crd i hi g x
theorem hq_map_inj (i : ℕ) (hi : i ≤ D.R.m) : Function.Injective (Submodule.map
    ((CF.crdN D i hi : (D.sp.X i).V →ₗ[D.host.E] (Fin (D.R.N i) → D.host.E)).restrictScalars (𝓞 D.host.E))) :=
  Submodule.map_injective_of_injective (CF.crdN D i hi).injective
variable {u : D.what₂.Word} {A : CF.AtTTied u} {P : ∀ i hi, CF.LvTied u A i hi} {K : CF.ClsPTied u}
def hqLatP (K : CF.ClsPTied u) (c : (D.fm u).clsP) : Submodule (𝓞 D.host.E) D.sp.X'.V :=
  (K.lat c).map (((CF.crdP D).symm : (Fin (D.R.N D.R.m - 1) → D.host.E) →ₗ[D.host.E] D.sp.X'.V).restrictScalars (𝓞 D.host.E))
variable (T : CF.TilTied u A K (P D.R.m le_rfl))
def lastSpaceVector : (D.sp.X D.R.m).V := (CF.crdN D D.R.m le_rfl).symm T.z0
theorem lastVector_coords : T.z0 = CF.crdN D D.R.m le_rfl (lastSpaceVector T) := ((CF.crdN D D.R.m le_rfl).apply_symm_apply T.z0).symm
theorem lastVector_mem_span : lastSpaceVector T ∈ Submodule.span D.host.E {D.sp.z} := by
  obtain ⟨a, ha⟩ := T.lastCoordinateUniformizerVector_spans_orthogonal_line
  refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
  unfold lastSpaceVector
  rw [LinearEquiv.eq_symm_apply, map_smul, ha]
  rfl
theorem lastVector_norm : (D.sp.X D.R.m).hT (lastSpaceVector T) (lastSpaceVector T) = ((D.mem u).A.T : D.host.E) := by
  rw [hx_hform D.R.m le_rfl, ← lastVector_coords]
  exact T.hermitianForm_lastCoordinateUniformizerVector_self
def hqTilG (c : (D.fm u).clsP) : CH.GX D D.R.m := hqG D.R.m le_rfl (T.ga c)
set_option maxHeartbeats 1000000 in
theorem hq_til_lat (c : (D.fm u).clsP) :
    gmap (hqTilG T c).1 (D.clsLat u D.R.m ((D.fm u).til c)) =
      (hqLatP K c).map (D.sp.iX'.restrictScalars (𝓞 D.host.E)) ⊔ Submodule.span (𝓞 D.host.E) {lastSpaceVector T} := by
  apply hq_map_inj D.R.m le_rfl
  rw [hqTilG, hqG_gmap, ← hx_clsCrd, T.til_lat c, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 1
  · unfold hqLatP
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  · congr 2
    exact lastVector_coords T
set_option maxHeartbeats 1000000 in
theorem hq_til_fv (c : (D.fm u).clsP) (v : (D.mem u).A.vT) (z : CH.Ld D u D.R.m ((D.fm u).til c)) (a : 𝓞 D.host.E)
    (ha : (a : D.host.E) = (D.sp.X D.R.m).hT (lastSpaceVector T) ((hqTilG T c).1 (z : (D.sp.X D.R.m).V))) :
    (D.fm u).fv D.R.m v _ (hxPr A P D.R.m v _ z) = A.res v a := by
  rw [hxPr_eq A P D.R.m le_rfl]
  refine T.til_fv v c (hxLd D.R.m le_rfl _ z) a ?_
  rw [ha, hx_hform D.R.m le_rfl, ← lastVector_coords, hqTilG, hqG_crd]
  rfl
set_option maxHeartbeats 4000000 in

def xpOf (levP : Formalism.L2.Herm.StepLevel0 D.sp.cm D.sp.X' D.host.g (Formalism.L2.Herm.crdLat D.sp.X' D.sp.X'.L0))
    (clsP : Formalism.L2.Herm.ClassTie D.sp.cm D.sp.X' (Formalism.L2.Herm.crdLat D.sp.X' D.sp.X'.L0) levP.U (D.fm u).stabilizer₂ (hqLatP K)) :
    AtTXp A P where
  lattice₂ := hqLatP K
  levP := levP
  clsP := clsP
  z0 := lastSpaceVector T
  cocycle_zero_mem_invariants := lastVector_mem_span T
  hermitianForm_lastCoordinateUniformizerVector_self := lastVector_norm T
  tilG := hqTilG T
  til_tie := fun c => ⟨hq_til_lat T c, fun v z a ha => hq_til_fv T c v z a ha⟩
end Formalism.L2.Col


