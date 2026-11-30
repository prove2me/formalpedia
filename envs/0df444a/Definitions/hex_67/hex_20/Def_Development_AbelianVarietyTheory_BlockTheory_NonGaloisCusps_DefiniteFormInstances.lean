-- Prove2me | Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:13:07.8342+00:00
-- url     : https://prove2.me/theorems/6720c0f0-bab7-48fb-9215-1b1ef4689ce3
-- title:
--   Definite Form Instances
-- statement:
--   Definitions and structural lemmas for Definite Form Instances, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/DefiniteFormInstances.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFormInstances
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
abbrev Vsp (D : D7) (j : ℕ) : @HSpace D.host.E _ _ D.host.cmStar :=
  letI := D.host.cmStar; D.sp.V j
def IsDefiniteForm {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) : Prop :=
  ∀ τ : E →+* ℂ, (∀ x : S.V, x ≠ 0 → 0 < (τ (S.hD x x)).re) ∨ (∀ x : S.V, x ≠ 0 → (τ (S.hD x x)).re < 0)
def Hyp (D : D7) (j : ℕ) : Prop :=
  letI := D.host.cmStar
  CMData D.host.F D.host.E ∧
  2 ≤ Module.finrank ℚ D.host.F ∧
  (∀ w : PlE D.host, ¬ IsSplitPl D.host w → w ∉ placesOver D.host.E 2) ∧
  Module.finrank D.host.E (Vsp D j).V = D.R.nV ∧
  IsDefiniteForm (Vsp D j) ∧
  ∀ w : PlE D.host, ¬ IsSplitPl D.host w → Formalism.HermitianLatticesTheory.IsUnimodularAt (Vsp D j).hT w.asIdeal (Vsp D j).L0
section Concl
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N} (B : NBC A)
def SphericalInert (j : ℕ) (π : B.AU j) : Prop := ∀ w : PlE H, ¬ IsSplitPl H w → B.sphAU j π w
def IsBaseChange (j : ℕ) (π : B.AU j) (Pa : List (Part A.CG)) : Prop :=
  (∀ p ∈ Pa, 1 ≤ p.a ∧ 1 ≤ p.d ∧ A.csd p.π) ∧
  Pa.Nodup ∧
  Formalism.MainNotions.N.rankIso N A Pa = R.nV ∧
  (∀ w : PlE H, IsSplitPl H w → Formalism.MainNotions.N.isoLoc N A Pa w = B.locAU j π w) ∧
  (∀ w : PlE H, ¬ IsSplitPl H w → A.unr (Formalism.MainNotions.N.isoLoc N A Pa w) ∧
    A.frobEig (Formalism.MainNotions.N.isoLoc N A Pa w) = Formalism.MainNotions.N.ubc R.nV (B.satAU j π w)) ∧
  ∀ τ : H.E →+* ℂ, Formalism.MainNotions.N.isoInf N A Pa τ = B.infW j (B.wtAU j π) τ
end Concl
def KappaDegreeStatement (D : D7) : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → Hyp D j →
    ∀ π : D.nbc.AU j, SphericalInert D.nbc j π → ∃ Pa : List (Part D.naut.CG), IsBaseChange D.nbc j π Pa
def KudlaFamilyStatement {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∀ x : ℝ, Fm.x1 < x → ∀ i : Fm.Ix x, KappaDegreeStatement (Fm.D x i)
def ClosedAbsoluteShare (𝒞 : FamClass) : Prop := Closed 𝒞 fun Fm _ => KudlaFamilyStatement Fm
section Comparison₂
open Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
def IsInstOf (D : D7) (j : ℕ) (I : AutInst) (e : I.E ≃+* D.host.E) : Prop :=
  letI := D.host.cmStar
  (∀ x, e (star x) = D.host.conj (e x)) ∧
  ∃ σ : Fin I.n ≃ Fin (Vsp D j).rank, (∀ a b, e (I.J a b) = (Vsp D j).gram (σ a) (σ b)) ∧
    ∀ x : Fin I.n → I.E, x ∈ I.L ↔ (∑ a, e (x a) • (Vsp D j).frame (σ a)) ∈ (Vsp D j).L0
def LiesUnder {E' : Type} [Field E'] [NumberField E'] (I : AutInst) (e : I.E ≃+* E')
    (v : HeightOneSpectrum (𝓞 I.F)) (w : HeightOneSpectrum (𝓞 E')) : Prop :=
  ∀ (y : 𝓞 I.F) (z : 𝓞 E'), (z : E') = e (algebraMap I.F I.E (y : I.F)) → (y ∈ v.asIdeal ↔ z ∈ w.asIdeal)
def Kloc (I : AutInst) (v : HeightOneSpectrum (𝓞 I.F)) : Set I.Gf :=
  {x | x ∈ I.Kset ∧ ∀ a : Af I.F, a v = 0 → ∀ s t, ((1 : I.E) ⊗ₜ[I.F] a) * (I.fmat x - 1) s t = 0}
variable {G X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
def IsClosedInv (ρ : G → (X →L[ℂ] X)) (U : Submodule ℂ X) : Prop :=
  IsClosed (U : Set X) ∧ ∀ g, ∀ f ∈ U, ρ g f ∈ U
def IsIrredSub (ρ : G → (X →L[ℂ] X)) (U : Submodule ℂ X) : Prop :=
  IsClosedInv ρ U ∧ U ≠ ⊥ ∧ ∀ U' ≤ U, IsClosedInv ρ U' → U' = ⊥ ∨ U' = U
def IsIsoSub (ρ : G → (X →L[ℂ] X)) (U U' : Submodule ℂ X) : Prop :=
  ∃ T : U ≃L[ℂ] U', ∀ g (f f' : U), (f' : X) = ρ g f → ((T f' : U') : X) = ρ g ((T f : U') : X)
def SpectrumTieAt (D : D7) (j : ℕ) : Prop :=
  ∃ (I : AutInst) (e : I.E ≃+* D.host.E), IsInstOf D j I e ∧
    ∃ (μf : Measure I.Gf) (_ : μf.IsHaarMeasure) (_ : SigmaFinite μf) (fund : Set I.GA)
      (ρ : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund)),
      I.IsFundDom (I.muA μf) fund ∧ I.IsRightReg μf fund ρ ∧
      ∃ cls : {U : Submodule ℂ (I.L2 μf fund) // IsIrredSub ρ U} → D.nbc.AU j,
        Function.Surjective cls ∧ (∀ U U', cls U = cls U' ↔ IsIsoSub ρ U.1 U'.1) ∧
        ∀ U (w : PlE D.host) (v : HeightOneSpectrum (𝓞 I.F)), ¬ IsSplitPl D.host w → LiesUnder I e v w →
          (D.nbc.sphAU j (cls U) w ↔ ∃ f ∈ U.1, f ≠ 0 ∧ ∀ k ∈ Kloc I v, ρ (1, k) f = f)
def SpectrumTie : FamClass := fun Fm =>
  ∀ x : ℝ, Fm.x1 < x → ∀ (i : Fm.Ix x) (j : ℕ), 1 ≤ j → j ≤ (Fm.D x i).R.m → SpectrumTieAt (Fm.D x i) j
def ClosedFamilySpectrumCondition (𝒞 : FamClass) : Prop := ClosedAbsoluteShare fun Fm => 𝒞 Fm ∧ SpectrumTie Fm
end Comparison₂
example (α : ℂ) : Formalism.MainNotions.N.ubc 3 {α} = {α, α⁻¹, 1} := by
  have : Odd 3 := by decide
  simp [Formalism.MainNotions.N.ubc, this]
end GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFormInstances


