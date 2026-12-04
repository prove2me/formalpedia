-- Prove2me | Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:24.140146+00:00
-- url     : https://prove2.me/theorems/bf9b7aef-c865-5a1a-bb85-88f5572e9b7e
-- title:
--   Det Jac Mat Coords Eq Transition Jacobian Det
-- statement:
--   Definitions and structural lemmas for Det Jac Mat Coords Eq Transition Jacobian Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DetJacMatCoordsEqTransitionJacobianDet.lean

import Mathlib
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChartMeasApplyOfSubset
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicSections
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_Points_PtsOver_secondCountableTopology
import Theorems.hex_94.hex_ef.Thm_GlobalTheory_Points_PtsOver_t2Space
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_90.hex_c6.Thm_GlobalTheory_TangentOrigin_eq_spMap_of_evalPt
import Theorems.hex_b6.hex_83.Thm_GlobalTheory_TopForm_IsFreeGen_formMap
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_ac.hex_86.Thm_P2M_GlobalTheory_TopForm_isFreeGen__Multi_52fc91f67394
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue
open scoped ContDiff
namespace GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
abbrev CxPts (p : Y ⟶ Sp k) (σ : k →+* ℂ) : Type := PtsOver p (spMap σ)
namespace CxPts
instance measurableSpace (Y : Scheme.{0}) : MeasurableSpace (Sp ℂ ⟶ Y) := borel _
instance borelSpace (Y : Scheme.{0}) : BorelSpace (Sp ℂ ⟶ Y) := ⟨rfl⟩
variable (p : Y ⟶ Sp k) (σ : k →+* ℂ)
instance t2Space [IsSeparated p] : T2Space (CxPts p σ) := PtsOver.t2Space p _
instance secondCountableTopology [LocallyOfFiniteType p] [QuasiCompact p] :
    SecondCountableTopology (CxPts p σ) := PtsOver.secondCountableTopology p _
def ptsIn (U : Y.Opens) : Set (CxPts p σ) := {y | ⊤ ≤ y.1 ⁻¹ᵁ U}
def ev (U : Y.Opens) (f : Γ(Y, U)) (y : CxPts p σ) : ℂ := valR y.1 U f
variable {p σ} {U W : Y.Opens} {y : CxPts p σ}
theorem ptsIn_mono (h : W ≤ U) : ptsIn p σ W ⊆ ptsIn p σ U := fun y hy => le_preimage_mono y.1 h hy
@[simp] theorem mem_ptsIn_inf : y ∈ ptsIn p σ (U ⊓ W) ↔ y ∈ ptsIn p σ U ∧ y ∈ ptsIn p σ W :=
  ⟨fun h => ⟨ptsIn_mono inf_le_left h, ptsIn_mono inf_le_right h⟩,
    fun h => le_preimage_inf h.1 h.2⟩
@[simp] theorem mem_ptsIn_top : y ∈ ptsIn p σ ⊤ := le_preimage_top _
def evHom (h : y ∈ ptsIn p σ U) : Γ(Y, U) →+* ℂ := (valMap y.1 U h).hom
def ofHom (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* ℂ) (h : ∀ a, φ (algX p U a) = σ a) : CxPts p σ :=
  ⟨Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec, TangentOrigin.eq_spMap_of_evalPt _ _ fun a => by
    have h₁ := le_preimage_specMap_fromSpec hU (CommRingCat.ofHom φ)
    have h₂ := congrArg (fun ψ : Γ(Y, U) ⟶ CommRingCat.of ℂ => ψ.hom (algX p U a))
      (valMap_specMap_fromSpec hU (CommRingCat.ofHom φ) h₁)
    exact (TangentOrigin.evalPt_constFn p _ U h₁ a).symm.trans (h₂.trans (h a))⟩
end CxPts
open CxPts
structure AlgChart (p : Y ⟶ Sp k) (σ : k →+* ℂ) (D : ℕ) where

  e : OpenPartialHomeomorph (CxPts p σ) (V D)

  U : Y.Opens

  affine : IsAffineOpen U

  x : Fin D → Γ(Y, U)

  etale : (MvPolynomial.eval₂Hom (algX p U) x).Etale

  source_subset : e.source ⊆ ptsIn p σ U

  apply_eq : ∀ y ∈ e.source, ∀ a, e y a = ev p σ U (x a) y

  holo : ∀ (W : Y.Opens) (f : Γ(Y, W)),
    DifferentiableOn ℂ (ev p σ W f ∘ e.symm) (e.target ∩ e.symm ⁻¹' ptsIn p σ W)
namespace AlgChart
variable {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ} (c c' : AlgChart p σ D)
theorem isFrame : IsFrame (dOn p c.x) := by
  refine ⟨c.affine, ?_⟩
  have h : IsFreeGen (MvPolynomial (Fin D) k)
      (dForm (algebraMap k (MvPolynomial (Fin D) k)) (MvPolynomial.X : Fin D → _)) := by
    have key (inst : Algebra k (MvPolynomial (Fin D) k))
        (e : inst = AddMonoidAlgebra.algebra) :
        IsFreeGen (MvPolynomial (Fin D) k) (@dWedge k _ _ _ inst D MvPolynomial.X) := by
      subst e
      have := isFreeGen_ιMulti (KaehlerDifferential.mvPolynomialBasis k (Fin D))
      rwa [funext (KaehlerDifferential.mvPolynomialBasis_apply k (Fin D))] at this
    exact key _ (Algebra.algebra_ext _ _ fun _ => rfl)
  have hC : (MvPolynomial.eval₂Hom (algX p c.U) c.x).comp (algebraMap k _) = algX p c.U :=
    RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ a
  have := h.formMap c.etale hC
  rw [formMap_dForm] at this
  simpa only [MvPolynomial.eval₂Hom_X'] using this
def restr (S : Set (CxPts p σ)) (hS : IsOpen S) : AlgChart p σ D where
  e := c.e.restrOpen S hS
  U := c.U
  affine := c.affine
  x := c.x
  etale := c.etale
  source_subset := inter_subset_left.trans c.source_subset
  apply_eq y hy := c.apply_eq y hy.1
  holo W f := (c.holo W f).mono fun _ hv => ⟨hv.1.1, hv.2⟩
def jacMat {W : Y.Opens} (f : Fin D → Γ(Y, W)) (y : CxPts p σ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun a b => fderiv ℂ (ev p σ W (f a) ∘ c.e.symm) (c.e y) (EuclideanSpace.single b 1)
end AlgChart
end GlobalTheory


