-- Prove2me | Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:36:44.832648+00:00
-- url     : https://prove2.me/theorems/6b5c7def-6934-5a00-8aaf-73c1bf915794
-- title:
--   Conj Emb Rt Of Ne
-- statement:
--   Definitions and structural lemmas for Conj Emb Rt Of Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ConjEmbRtOfNe.lean

import Mathlib
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b5.hex_5f.Thm_Formalism_L2_Pj_evalAt_mul
import Theorems.hex_3f.hex_bb.Thm_Formalism_L2_Pj_evalAt_one
import Theorems.hex_9c.hex_83.Thm_Formalism_L2_Pj_evalAt_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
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
namespace GlobalTheory.CompanionTheory.Ar.Small
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open Formalism.L2.Pj (FrPt FrMap Rul evR sOf embK Ix FromTest EvalWD IsNatural TRing)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
section Labels
def labelC : CMType H ⊕ CMType H → (E →+* ℂ)
  | .inl τ => τ.1
  | .inr τ => conjEmb τ.1
@[simp] theorem labelC_inl (τ : CMType H) : labelC (.inl τ) = τ.1 := rfl
@[simp] theorem labelC_inr (τ : CMType H) : labelC (.inr τ) = conjEmb τ.1 := rfl
theorem rt0_conj_neg_ne_zero (H : Host E) : starRingEnd ℂ H.rt0 = -H.rt0 := by
  have h := H.sqrt_neg_disc_sq
  have hd : (0 : ℝ) < H.d := by exact_mod_cast H.d_prime.pos
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.natCast_re,
    Complex.natCast_im, neg_zero] at hre him
  have h0 : H.rt0.re = 0 := by
    by_contra hne
    have : H.rt0.im = 0 := by
      have : H.rt0.re * H.rt0.im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hne
    rw [this] at hre
    nlinarith [mul_self_nonneg H.rt0.re]
  apply Complex.ext <;> simp [h0]
theorem rt0_ne_zero (H : Host E) : H.rt0 ≠ 0 := by
  intro h
  have h2 := H.sqrt_neg_disc_sq
  rw [h] at h2
  have : (H.d : ℂ) = 0 := by simpa using h2
  exact H.d_prime.ne_zero (by exact_mod_cast this)
theorem conjEmb_rt_ne (τ : CMType H) : conjEmb τ.1 (H.rt : E) ≠ H.rt0 := by
  intro h
  have h1 : starRingEnd ℂ (τ.1 (H.rt : E)) = H.rt0 := h
  rw [τ.2, rt0_conj_neg_ne_zero] at h1
  exact rt0_ne_zero H (by linear_combination (-1 / 2 : ℂ) * h1)
theorem conjEmb_rt_of_ne {σ : E →+* ℂ} (h : σ (H.rt : E) ≠ H.rt0) : conjEmb σ (H.rt : E) = H.rt0 := by
  have h1 : (H.rt : E) ^ 2 = -(H.d : E) := by
    have := congrArg (algebraMap (𝓞 E) E) H.rt_sq
    simpa using this
  have h2 : σ (H.rt : E) ^ 2 = H.rt0 ^ 2 := by rw [← map_pow, h1, H.sqrt_neg_disc_sq]; simp
  have h3 : σ (H.rt : E) = -H.rt0 := (sq_eq_sq_iff_eq_or_eq_neg.1 h2).resolve_left h
  show starRingEnd ℂ (σ (H.rt : E)) = H.rt0
  rw [h3, map_neg, rt0_conj_neg_ne_zero, neg_neg]
theorem conjEmb_conjEmb (σ : E →+* ℂ) : conjEmb (conjEmb σ) = σ := by
  ext x; simp [conjEmb]
theorem labelC_bijective (H : Host E) : Function.Bijective (labelC (H := H)) := by
  refine ⟨?_, fun σ => ?_⟩
  · rintro (τ | τ) (τ' | τ') h
    · exact congrArg _ (Subtype.ext h)
    · exact absurd ((show τ.1 = conjEmb τ'.1 from h) ▸ τ.2) (conjEmb_rt_ne τ')
    · exact absurd ((show τ'.1 = conjEmb τ.1 from h.symm) ▸ τ'.2) (conjEmb_rt_ne τ)
    · refine congrArg _ (Subtype.ext ?_)
      rw [← conjEmb_conjEmb τ.1, ← conjEmb_conjEmb τ'.1]
      exact congrArg conjEmb h
  · by_cases h : σ (H.rt : E) = H.rt0
    · exact ⟨.inl ⟨σ, h⟩, rfl⟩
    · exact ⟨.inr ⟨conjEmb σ, conjEmb_rt_of_ne h⟩, conjEmb_conjEmb σ⟩
def labelEquiv (H : Host E) : CMType H ⊕ CMType H ≃ (E →+* ℂ) := Equiv.ofBijective labelC (labelC_bijective H)
theorem mult_labelC (D : Datum H) (s : CMType H ⊕ CMType H) : D.mult (labelC s) = labelRk D s := by
  rcases s with τ | τ
  · exact if_pos τ.2
  · exact if_neg (conjEmb_rt_ne τ)
def labelFin (D : Datum H) (s : CMType H ⊕ CMType H) (i : Fin (labelRk D s)) : Fin (D.mult (labelC s)) :=
  Fin.cast (mult_labelC D s).symm i
def labelIx (D : Datum H) (q : Σ s, Fin (labelRk D s)) : Ix D := some ⟨labelC q.1, labelFin D q.1 q.2⟩
def rootFrameIx (D : Datum H) (r : RootIx D) : Ix D := labelIx D (HodgeCpt.rootIdx D r)
end Labels
section Model
variable {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {S : Type} [CommRing S] [Algebra c.F S]
def ptF (y : FrPt Xo c S) : Sp S ⟶ Xo.XF c :=
  pullback.lift y.x (spMap (algebraMap c.F S)) (by
    rw [y.x_over, sOf, ← Spec.map_comp, ← CommRingCat.ofHom_comp])
@[reassoc (attr := simp)] theorem ptF_fst (y : FrPt Xo c S) : ptF y ≫ pullback.fst _ _ = y.x :=
  pullback.lift_fst _ _ _
variable (Y : Model Xo c β)
def ptY (y : FrPt Xo c S) : Sp S ⟶ Y.X := ptF y ≫ Y.j
def tanF (y : FrPt Xo c S) (τ : E →+* ℂ) (i : Fin (D.mult τ)) : Sp (DualNumber S) ⟶ Y.oF.t.G.left :=
  Y.m0.cart.1.lift (y.u τ i) (spMap (algebraMap S (DualNumber S)) ≫ ptF y) (by
    rw [(y.tan τ i).1, Category.assoc, ptF_fst])
def tanY (y : FrPt Xo c S) (τ : E →+* ℂ) (i : Fin (D.mult τ)) : Sp (DualNumber S) ⟶ Y.t.G.left :=
  tanF Y y τ i ≫ Y.m.φ
variable {T : Type} [CommRing T] [Algebra c.F T]
end Model
section Gen
variable {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (D.p + D.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y Sys}
abbrev cstAlg (Or : RootOrigin Y S RM Fx) : Algebra c.F RM.Ω := Or.𝔐.cst.toAlgebra
structure GenFrame (Or : RootOrigin Y S RM Fx) where

  y₀ : letI := cstAlg Or; FrPt Xo c RM.Ω
  pt_eq : letI := cstAlg Or; ptY Y y₀ = Or.𝔐.ξ ≫ Or.𝔐.f
  tan_eq : letI := cstAlg Or; ∀ s i,
    tanY Y y₀ (labelC s) (labelFin D s i) = (Or.𝔐.M.pt (Or.Fl.b s i)).left ≫ Or.𝔐.m.φ
  test : letI := cstAlg Or
    FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) y₀
namespace GenFrame
variable {Or : RootOrigin Y S RM Fx} (Fr : GenFrame Or)
def rd (f : Rul Xo c) : RM.Ω := letI := cstAlg Or; evR Xo c f Fr.y₀
@[simp] theorem rd_zero : Fr.rd 0 = 0 := letI := cstAlg Or; Formalism.L2.Pj.evalAt_zero _ _ _
@[simp] theorem rd_one : Fr.rd 1 = 1 := letI := cstAlg Or; Formalism.L2.Pj.evalAt_one _ _ _ Fr.test
theorem rd_add (f g : Rul Xo c) : Fr.rd (f + g) = Fr.rd f + Fr.rd g :=
  letI := cstAlg Or; Formalism.L2.Pj.evalAt_add _ _ f g _
theorem rd_mul (f g : Rul Xo c) : Fr.rd (f * g) = Fr.rd f * Fr.rd g :=
  letI := cstAlg Or; Formalism.L2.Pj.evalAt_mul _ _ f g _
set_option synthInstance.maxHeartbeats 200000 in

theorem rd_smul (a : c.F) (f : Rul Xo c) : Fr.rd (a • f) = Or.𝔐.cst a * Fr.rd f :=
  letI := cstAlg Or; Formalism.L2.Pj.evalAt_smul _ _ a f _
def rdHom : Rul Xo c →+* RM.Ω where
  toFun := Fr.rd
  map_one' := Fr.rd_one
  map_mul' := Fr.rd_mul
  map_zero' := Fr.rd_zero
  map_add' := Fr.rd_add
set_option synthInstance.maxHeartbeats 200000 in

example (a : c.F) : Fr.rd (algebraMap c.F (Rul Xo c) a) = Or.𝔐.cst a := by
  rw [Algebra.algebraMap_eq_smul_one, rd_smul, rd_one, _root_.mul_one]
end GenFrame
end Gen
example (τ : CMType H) : D.mult (conjEmb τ.1) = D.q := mult_labelC D (.inr τ)
example (τ : CMType H) (hp : 0 < D.p) :
    rootFrameIx D (τ, ⟨0, by omega⟩) = labelIx D ⟨.inl τ, ⟨0, hp⟩⟩ := by
  simp [rootFrameIx, HodgeCpt.rootIdx, hp]
example (τ : CMType H) (hq : 0 < D.q) :
    rootFrameIx D (τ, ⟨D.p + D.q - 1, by omega⟩) = labelIx D ⟨.inr τ, ⟨0, hq⟩⟩ := by
  have h : ¬ D.p + D.q - 1 < D.p := by omega
  simp [rootFrameIx, HodgeCpt.rootIdx, h]
end GlobalTheory.CompanionTheory.Ar.Small


