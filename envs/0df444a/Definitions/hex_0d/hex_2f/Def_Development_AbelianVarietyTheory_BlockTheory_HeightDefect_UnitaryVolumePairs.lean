-- Prove2me | Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnitaryVolumePairs
-- name    : Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnitaryVolumePairs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:31:13.667828+00:00
-- url     : https://prove2.me/theorems/0d2f85cf-02ea-59cf-996c-94b45a6129c9
-- title:
--   Unitary Volume Pairs
-- statement:
--   Definitions and structural lemmas for Unitary Volume Pairs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/UnitaryVolumePairs.lean

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.UnitaryVolumePairs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Volume
variable {D : D7}
def IsRealFrames (V : HSp D) (P Q : ℕ) (A : D.what₂.Tau → Matrix (Fin P ⊕ Fin Q) (Fin V.rank) ℂ) : Prop :=
  P + Q = V.rank ∧ ∀ ρ, (A ρ).conjTranspose * Formalism.UG.Jpq P Q * A ρ = gramAt D V ρ
def volBox (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) {P Q : ℕ}
    (A : D.what₂.Tau → Matrix (Fin P ⊕ Fin Q) (Fin V.rank) ℂ) (B : D.what₂.Tau → Set (UpqT P Q)) : Set (GA D V) :=
  {h | ∃ k ∈ KsphC V ∅, ∃ g ∈ GinfC V, h = k * g ∧
    ∀ ρ, ∃ b ∈ B ρ, UpqT.mat b * A ρ = A ρ * infMat D.sp.cm.sig V.gram (θ ρ) g}
def IsProductForm (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) {P Q : ℕ}
    (A : D.what₂.Tau → Matrix (Fin P ⊕ Fin Q) (Fin V.rank) ℂ) (μ : Measure (GA D V)) : Prop :=
  ∀ B : D.what₂.Tau → Set (UpqT P Q), (∀ ρ, MeasurableSet (B ρ)) →
    μ (volBox θ V A B) = ∏ ρ, D.cd.cd P Q (B ρ)
def IsVolMeasure (V : HSp D) (P Q : ℕ) (μ : Measure (GA D V)) : Prop :=
  μ.IsHaarMeasure ∧ ∃ θ, IsInfFam θ ∧
    ∃ A : D.what₂.Tau → Matrix (Fin P ⊕ Fin Q) (Fin V.rank) ℂ, IsRealFrames V P Q A ∧ IsProductForm θ V A μ
def IsVolPair (V : HSp D) (P Q : ℕ) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) : Prop :=
  IsVolMeasure V P Q μ ∧ IsFundamentalDomain (GQ V) 𝓕 μ
def IsOfKind (V : HSp D) (P Q : ℕ) : Prop := V.SigOK ∧ ∀ τ, V.sig τ = (P, Q)
variable (D)
def VolumeTie : Prop :=
  ∀ (V : HSp D) (P Q : ℕ), IsOfKind V P Q →
    (∃ μ 𝓕, IsVolPair V P Q μ 𝓕) ∧ ∀ μ 𝓕, IsVolPair V P Q μ 𝓕 → μ 𝓕 = ENNReal.ofReal (D.vol V)
def VolMeasureUnique : Prop :=
  ∀ (V : HSp D) (P Q : ℕ) (μ : Measure (GA D V)), IsVolMeasure V P Q μ →
    (∀ θ, IsInfFam θ → ∀ A, IsRealFrames V P Q A → IsProductForm θ V A μ) ∧
    ∀ μ', IsVolMeasure V P Q μ' → μ' = μ
def VolPairExists : Prop :=
  ∀ (V : HSp D) (P Q : ℕ), IsOfKind V P Q →
    (∃ μ 𝓕, IsVolPair V P Q μ 𝓕) ∧ ∀ μ 𝓕, IsVolPair V P Q μ 𝓕 → 0 < μ 𝓕 ∧ μ 𝓕 < ⊤
end Volume
section Ideles
variable (D : D7)
abbrev AE : Type := AF D.host.F ⊗[D.host.F] D.host.E
abbrev IdE : Type := (AE D)ˣ
abbrev IdF : Type := (AF D.host.F)ˣ
def infPart : AE D →+* Ainf D.host.F ⊗[D.host.F] D.host.E :=
  (Algebra.TensorProduct.map (fstA D.host.F) (AlgHom.id D.host.F D.host.E)).toRingHom
def finPart : AE D →+* Af D.host.F ⊗[D.host.F] D.host.E :=
  (Algebra.TensorProduct.map (sndA D.host.F) (AlgHom.id D.host.F D.host.E)).toRingHom
def locPart (v : HeightOneSpectrum (𝓞 D.host.F)) : AE D →+* Fv D.host.F v ⊗[D.host.F] D.host.E :=
  (Algebra.TensorProduct.map (evalV D.host.F v) (AlgHom.id D.host.F D.host.E)).toRingHom.comp (finPart D)
def ratE : D.host.Eˣ →* IdE D := Units.map (incA D).toMonoidHom
def resF : IdF D →* IdE D :=
  Units.map (Algebra.TensorProduct.includeLeftRingHom :
    AF D.host.F →+* AF D.host.F ⊗[D.host.F] D.host.E).toMonoidHom
def ratF : D.host.Fˣ →* IdF D := Units.map (algebraMap D.host.F (AF D.host.F)).toMonoidHom
def conjId : IdE D →* IdE D := Units.map (sigR (AF D.host.F) D.sp.cm.sig).toMonoidHom
def normId : IdE D →* IdE D := MonoidHom.id (IdE D) * conjId D
def intAfE : AddSubgroup (Af D.host.F ⊗[D.host.F] D.host.E) :=
  AddSubgroup.closure {y | ∃ a ∈ intAf D.host.F, ∃ x : 𝓞 D.host.E, y = a ⊗ₜ[D.host.F] (x : D.host.E)}
def IsIntUnit (u : IdE D) : Prop :=
  infPart D u = 1 ∧ finPart D u ∈ intAfE D ∧ finPart D (u⁻¹ : IdE D) ∈ intAfE D
end Ideles
section Hecke
variable (D : D7)
def HeckeChar : Subgroup (IdE D →* Circle) where
  carrier := {χ | Continuous χ ∧ ∀ x, χ (ratE D x) = 1}
  one_mem' := ⟨continuous_const, fun _ => rfl⟩
  mul_mem' := by
    rintro χ ψ ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨h1.mul h3, fun x => by simp [h2 x, h4 x]⟩
  inv_mem' := by
    rintro χ ⟨h1, h2⟩
    exact ⟨h1.inv, fun x => by simp [h2 x]⟩
def normGroup : Subgroup (IdF D) := (ratF D).range ⊔ (normId D).range.comap (resF D)
open Classical in

def eta (a : IdF D) : ℂ := if a ∈ normGroup D then 1 else -1
variable {D}
def IsAtPlace (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (ρ : D.what₂.Tau) (u : IdE D) : Prop :=
  finPart D u = 1 ∧ ∀ ρ', ρ' ≠ ρ → θ ρ' (infPart D u) = 1
def HasExponent (χ : IdE D →* Circle) (ρ : D.what₂.Tau) (a : ℚ) : Prop :=
  ∃ n : ℤ, (n : ℚ) = 2 * a ∧ ∃ θ, IsInfFam θ ∧ ∀ u : IdE D, IsAtPlace θ ρ u →
    (χ u : ℂ) = (θ ρ (infPart D u) / (‖θ ρ (infPart D u)‖ : ℂ)) ^ n
def HasCircleExponent (χ : IdE D →* Circle) (ρ : D.what₂.Tau) (a : ℚ) : Prop :=
  ∃ n : ℤ, (n : ℚ) = 2 * a ∧ ∃ θ, IsInfFam θ ∧ ∀ u : IdE D, IsAtPlace θ ρ u → ‖θ ρ (infPart D u)‖ = 1 →
    (χ u : ℂ) = θ ρ (infPart D u) ^ n
def RestrictsToEtaPow (χ : IdE D →* Circle) (k : ℕ) : Prop := ∀ a : IdF D, (χ (resF D a) : ℂ) = eta D a ^ k
def TrivialOnF (χ : IdE D →* Circle) : Prop := ∀ a : IdF D, χ (resF D a) = 1
def IsUnramified (χ : IdE D →* Circle) : Prop := ∀ u, IsIntUnit D u → χ u = 1
def IsUnramifiedAt (χ : IdE D →* Circle) (v : HeightOneSpectrum (𝓞 D.host.F)) : Prop :=
  ∀ u, IsIntUnit D u → (∀ v', v' ≠ v → locPart D v' u = 1) → χ u = 1
def IsUnramifiedOutside (χ : IdE D →* Circle) (S : Set (HeightOneSpectrum (𝓞 D.host.F))) : Prop :=
  ∀ v, v ∉ S → IsUnramifiedAt χ v
def conjChar (χ : IdE D →* Circle) : IdE D →* Circle := χ.comp (conjId D)
def IsEtaTilde (χ : IdE D →* Circle) : Prop :=
  χ ∈ HeckeChar D ∧ IsUnramified χ ∧ RestrictsToEtaPow χ 1 ∧ ∀ ρ, HasExponent χ ρ (1 / 2)
def IsAttached (V : HSp D) (χ : IdE D →* Circle) : Prop := χ ∈ HeckeChar D ∧ RestrictsToEtaPow χ V.rank
variable (D) in

def FirstPropositionFrame : Subgroup (IdE D) := (normId D).ker
def IsUnitaryOneReading (χ : IdE D →* Circle) (μ : FirstPropositionFrame D →* Circle) : Prop :=
  ∀ (x : IdE D) (y : FirstPropositionFrame D), (y : IdE D) = x * (conjId D x)⁻¹ → μ y = χ x
def IsDetReading (V : HSp D) (χ : IdE D →* Circle) (φ : GA D V →* Circle) : Prop :=
  ∀ (g : GA D V) (x : IdE D), Matrix.GeneralLinearGroup.det (matHom V g) = x * (conjId D x)⁻¹ → φ g = χ x
variable (D)
def EtaChar : Prop :=
  (∀ a b, eta D (a * b) = eta D a * eta D b) ∧ Continuous (eta D) ∧ (∃ a, eta D a = -1) ∧
  (∀ a, IsIntUnit D (resF D a) → eta D a = 1) ∧
  ∀ θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ), IsInfFam θ → ∀ a, finPart D (resF D a) = 1 →
    eta D a = ∏ ρ, θ ρ (infPart D (resF D a)) / (‖θ ρ (infPart D (resF D a))‖ : ℂ)
def ExponentExists : Prop :=
  ∀ χ ∈ HeckeChar D, ∀ ρ, (∃! a, HasCircleExponent χ ρ a) ∧
    ∀ k : ℕ, RestrictsToEtaPow χ k → ∀ a, HasCircleExponent χ ρ a →
      HasExponent χ ρ a ∧ ∃ m : ℤ, a = (k : ℚ) / 2 + m
def EtaTildeCriterion : Prop :=
  ∀ n : D.what₂.Tau → ℤ, (∀ ρ, Odd (n ρ)) →
    ((∃ χ ∈ HeckeChar D, IsUnramified χ ∧ RestrictsToEtaPow χ 1 ∧ ∀ ρ, HasExponent χ ρ ((n ρ : ℚ) / 2)) ↔
      UpperTheory.MU (fun ρ => tauE D ρ) (fun ρ => (n ρ - 1) / 2))
def EtaTildeExists : Prop :=
  (∃ χ : IdE D →* Circle, IsEtaTilde χ) ∧ ∀ χ : IdE D →* Circle, IsEtaTilde χ → conjChar χ = χ⁻¹
def UnitaryOneReadingExists : Prop :=
  ∀ χ : IdE D →* Circle, Continuous χ →
    ((∃ μ, IsUnitaryOneReading χ μ) ↔ TrivialOnF χ) ∧
    ∀ μ, IsUnitaryOneReading χ μ → (∀ μ', IsUnitaryOneReading χ μ' → μ' = μ) ∧ Continuous μ ∧
      ((∀ y : FirstPropositionFrame D, (y : IdE D) ∈ (ratE D).range → μ y = 1) ↔ ∀ x, χ (ratE D x) = 1)
end Hecke
section Witt
variable {D : D7}
def IsMinusHyp (V : HSp D) (i : ℕ) (V' : HSp D) : Prop :=
  ∃ (ι : V'.V →ₗ[D.host.E] V.V) (e f : Fin i → V.V),
    HSpace.IsIsomEmb V' V ι ∧
    (∀ a b, V.hD (e a) (e b) = 0) ∧ (∀ a b, V.hD (f a) (f b) = 0) ∧
    (∀ a b, V.hD (e a) (f b) = if a = b then 1 else 0) ∧
    (∀ a x, V.hD (ι x) (e a) = 0 ∧ V.hD (ι x) (f a) = 0) ∧
    LinearMap.range ι ⊔ Submodule.span D.host.E (Set.range e ∪ Set.range f) = ⊤
def IsTowerMember (V : HSp D) (i : ℕ) (V' : HSp D) : Prop := IsMinusHyp V i V' ∧ V'.SigOK
def IsLowerMember (V V' : HSp D) : Prop := ∃ i, 1 ≤ i ∧ IsTowerMember V i V'
def IsAnisotropic (V : HSp D) : Prop := ∀ x : V.V, V.hD x x = 0 → x = 0
def HasWittIndex (V : HSp D) (ρ : ℕ) : Prop := ∃ Van : HSp D, IsAnisotropic Van ∧ IsMinusHyp V ρ Van
def TowerTie (X : ThetaX D) : Prop :=
  ∀ t j ρ, j ≤ D.R.m → HasWittIndex (X.Ys t j) ρ → ∀ i, i ≤ ρ → IsTowerMember (X.Ys t j) i (X.YsLow t j i)
variable (D)
def WittTowerExists : Prop :=
  ∀ V : HSp D, (∃! ρ, HasWittIndex V ρ) ∧
    (∀ ρ, HasWittIndex V ρ → ∀ i, (∃ V', IsTowerMember V i V') ↔ i ≤ ρ) ∧
    (∀ i V' V'', IsMinusHyp V i V' → IsMinusHyp V i V'' →
      ∃ φ : V'.V ≃ₗ[D.host.E] V''.V, HSpace.IsIsomEmb V' V'' φ.toLinearMap) ∧
    ∀ i V', IsTowerMember V i V' → V'.rank + 2 * i = V.rank ∧
      (V.SigOK → ∀ τ, V.sig τ = ((V'.sig τ).1 + i, (V'.sig τ).2 + i))
end Witt
end GlobalTheory.IndefiniteRowSideFullHecke.UnitaryVolumePairs
end


