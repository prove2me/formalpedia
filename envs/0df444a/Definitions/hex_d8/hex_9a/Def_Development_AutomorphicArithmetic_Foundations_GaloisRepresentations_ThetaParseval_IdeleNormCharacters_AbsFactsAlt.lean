-- Prove2me | Definitions.hex_d8.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_AbsFactsAlt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_AbsFactsAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:35:42.235717+00:00
-- url     : https://prove2.me/theorems/d89ae18a-7f2d-57c7-9c91-b4ae7f2946d0
-- title:
--   Abs Facts Alt
-- statement:
--   Definitions and structural lemmas for Abs Facts Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/IdeleNormCharacters/AbsFactsAlt.lean

import Mathlib
import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_ee.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_RowDefOfOdd
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_35.hex_89.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_inf
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Host Formalism.ConjugateSelfDual Neutral.B1 ReciprocityTheory.Gal
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HeckeGal GlobalTheory.CuspRep
namespace UpperTheory.Gal.TP.Chr
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def pl (φ : E →+* ℂ) : InfinitePlace (maximalRealSubfield E) := (InfinitePlace.mk φ).comap (algebraMap (maximalRealSubfield E) E)
open Classical in

def typ (emb : ∀ w : InfinitePlace (maximalRealSubfield E), EmbOver E w) (a b : InfinitePlace (maximalRealSubfield E) → ℤ) (φ : E →+* ℂ) : ℤ :=
  if φ = (emb (pl φ)).1 then a (pl φ) else b (pl φ)
def InfExp (emb : ∀ w : InfinitePlace (maximalRealSubfield E), EmbOver E w) (μ : HChar E) (m : InfinitePlace (maximalRealSubfield E) → ℤ) : Prop :=
  ∀ k : Eˣ, ((μ.inf k : ℂˣ) : ℂ) = ∏ w, ((emb w).1 (k : E) / ‖(emb w).1 (k : E)‖) ^ m w
def Reads (μ : HChar E) (χ : Chr (maximalRealSubfield E) E) : Prop :=
  ∀ z : (AE (maximalRealSubfield E) E)ˣ, (χ z : ℂ) =
    ((μ.1 (Units.map (GlobalTheory.UnitaryHeckeBaseChange.adeleEquiv (GlobalTheory.GalOfCusp.isCMExt_real E)).toRingHom.toMonoidHom z) : ℂˣ) : ℂ)
def ChrEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
    (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) →
    ∀ (emb : ∀ w : InfinitePlace (maximalRealSubfield E), EmbOver E w) (w₀ : HeightOneSpectrum (𝓞 E)) (m : InfinitePlace (maximalRealSubfield E) → ℤ), (∀ w, Odd (m w)) →
    ∃ (χ : Chr (maximalRealSubfield E) E) (ψ : ℕ → ℤ → HChar E), UnrAt χ w₀ ∧
      (∀ k : ℕ, IsHecke (maximalRealSubfield E) E (χ ^ k) ∧ HasExp emb (χ ^ k) (fun w => k * m w) ∧
        ∀ j : ℕ, j % 2 = k % 2 → ResEtaPow (Units.map (algebraMap (maximalRealSubfield E) (AF (maximalRealSubfield E))).toMonoidHom).range (χ ^ k) j) ∧
      (∀ k s w, ((ψ k s).UnrAt w ↔ UnrAt (χ ^ k) w) ∧
        (((ψ k s).val w : ℂˣ) : ℂ) = ((val χ w : ℂˣ) : ℂ) ^ k * ((normV w : ℕ) : ℂ) ^ (-(s : ℂ) / 2)) ∧
      (∀ (k : ℕ) (s : ℤ), Even (k + s) → IsAlgPos (ψ k s) (typ emb (fun w => (s + k * m w) / 2) fun w => (s - k * m w) / 2)) ∧
      ∀ k k' s s', ψ k s = ψ k' s' → k = k'
def MuEmb : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
    (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) →
    ∀ (emb : ∀ w : InfinitePlace (maximalRealSubfield E), EmbOver E w) (w₀ : HeightOneSpectrum (𝓞 E)) (m : InfinitePlace (maximalRealSubfield E) → ℤ), (∀ w, Odd (m w)) →
    ∃ μ : HChar E, μ.IsUnitary ∧ (∀ x, μ.1 (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.ideleMap (maximalRealSubfield E) E x) = (GlobalTheory.GalOfCusp.quadChar E).1 x) ∧
      InfExp emb μ m ∧ μ.UnrAt w₀
def ReadEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (μ : HChar E), μ.IsUnitary →
    ∃ χ : Chr (maximalRealSubfield E) E, Reads μ χ ∧ IsHecke (maximalRealSubfield E) E χ
def ReadLoc : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (μ : HChar E) (χ : Chr (maximalRealSubfield E) E), Reads μ χ → ∀ w, locChar χ w = μ.loc w
def ReadRes : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (μ : HChar E) (χ : Chr (maximalRealSubfield E) E), Reads μ χ →
    (∀ x, μ.1 (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.ideleMap (maximalRealSubfield E) E x) = (GlobalTheory.GalOfCusp.quadChar E).1 x) →
    ResEtaPow (Units.map (algebraMap (maximalRealSubfield E) (AF (maximalRealSubfield E))).toMonoidHom).range χ 1
def ReadExp : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (emb : ∀ w : InfinitePlace (maximalRealSubfield E), EmbOver E w) (μ : HChar E)
    (χ : Chr (maximalRealSubfield E) E) (m : InfinitePlace (maximalRealSubfield E) → ℤ), Reads μ χ → InfExp emb μ m → HasExp emb χ m
def AbsFacts : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (emb : ∀ w : InfinitePlace (maximalRealSubfield E), EmbOver E w) (z : ℂ),
    (∀ w, (Model.absC E z).UnrAt w ∧ (((Model.absC E z).val w : ℂˣ) : ℂ) = ((normV w : ℕ) : ℂ) ^ (-z)) ∧
    ∀ k : Eˣ, (((Model.absC E z).inf k : ℂˣ) : ℂ) = ∏ w, ((‖(emb w).1 (k : E)‖ : ℝ) : ℂ) ^ (2 * z)
def TypProd : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (emb : ∀ w : InfinitePlace (maximalRealSubfield E), EmbOver E w)
    (a b : InfinitePlace (maximalRealSubfield E) → ℤ) (x : E),
    ∏ φ : E →+* ℂ, φ x ^ typ emb a b φ = ∏ w, (emb w).1 x ^ a w * (starRingEnd ℂ ((emb w).1 x)) ^ b w
def TypVal : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (emb : ∀ w : InfinitePlace (maximalRealSubfield E), EmbOver E w)
    (a b : InfinitePlace (maximalRealSubfield E) → ℤ) (w : InfinitePlace (maximalRealSubfield E)),
    typ emb a b (emb w).1 = a w ∧ typ emb a b (ComplexEmbedding.conjugate (emb w).1) = b w
def ExpInj : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (emb : ∀ w : InfinitePlace (maximalRealSubfield E), EmbOver E w)
    (m m' : InfinitePlace (maximalRealSubfield E) → ℤ) (s s' : ℤ),
    (∀ k : Eˣ, ∏ w, ((emb w).1 (k : E) / ‖(emb w).1 (k : E)‖) ^ m w * ((‖(emb w).1 (k : E)‖ : ℝ) : ℂ) ^ s =
      ∏ w, ((emb w).1 (k : E) / ‖(emb w).1 (k : E)‖) ^ m' w * ((‖(emb w).1 (k : E)‖ : ℝ) : ℂ) ^ s') → m = m'
end UpperTheory.Gal.TP.Chr
end


