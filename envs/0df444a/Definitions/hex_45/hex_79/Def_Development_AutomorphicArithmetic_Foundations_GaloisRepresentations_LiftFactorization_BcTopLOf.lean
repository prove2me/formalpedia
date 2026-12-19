-- Prove2me | Definitions.hex_45.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LiftFactorization_BcTopLOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LiftFactorization_BcTopLOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T03:10:29.779738+00:00
-- url     : https://prove2.me/theorems/4579bef0-93c7-5de1-b4f9-96fc601b367d
-- title:
--   Bc Top LOf
-- statement:
--   Definitions and structural lemmas for Bc Top LOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LiftFactorization/BcTopLOf.lean

import Mathlib
import Definitions.hex_8b.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LiftFactorization_RamLiftOf
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp GlobalTheory.GalCut GlobalTheory.RealGal GlobalTheory.UnitaryBC UpperTheory.V.Published UpperTheory.Gal.UnramifiedFromSplittingCriterion UpperTheory.ConvolutionTheory.Sph
namespace UpperTheory.Gal.AbelianGaloisNormality
def Ab (F Ω M : Type) [Field F] [Field Ω] [Algebra F Ω] [Field M] [Algebra M Ω] : Prop :=
  ∀ g h : G F Ω, Fixes M (g * h * g⁻¹ * h⁻¹)
def SqFix (Ω Y M : Type) [Field Ω] [Field Y] [Algebra Y Ω] [Field M] [Algebra M Ω] : Prop :=
  ∃ (x : Ω) (n : ℤ), x ^ 2 = (n : Ω) ∧ ∀ (F : Type) [Field F] [Algebra F Ω] (g : G F Ω), Fixes Y g → g x = x → Fixes M g
def Three {E : Type} [Field E] [NumberField E] (M : Type) [Field M] [NumberField M] [IsCMField M] [Algebra E M]
    (t : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∃ w₁ w₂ w₃ : HeightOneSpectrum (𝓞 M), w₁.under (𝓞 E) = t ∧ w₂.under (𝓞 E) = t ∧ w₃.under (𝓞 E) = t ∧
    GlobalTheory.Cong.Apart w₁ w₂ ∧ GlobalTheory.Cong.Apart w₁ w₃ ∧ GlobalTheory.Cong.Apart w₂ w₃
def BCTop : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ), l.Prime →
    ∀ a : ℕ, 1 ≤ a → ∀ (π : CuspSub E a) (Z : Set (HeightOneSpectrum (𝓞 E))), Z.Finite →
    ∀ N : Subgroup (G E Ω), IsOpen (N : Set (G E Ω)) →
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsCMField M) (_ : Algebra M Ω) (_ : IsAlgClosure M Ω)
      (_ : Algebra E M) (_ : IsScalarTower E M Ω), Layers Ω E M ∧
      (∀ (F : Type) [Field F] [Algebra F Ω], Ab F Ω E → Ab F Ω M) ∧ GlobalTheory.AboveL.SolvDisj M N ∧
      Spl Ω M (Z ∪ {t | ((l : ℕ) : 𝓞 E) ∈ t.asIdeal}) ∧ SplTop M Z ∧ FieldOK l M ∧
      (∀ t ∈ Z ∪ {t | ((l : ℕ) : 𝓞 E) ∈ t.asIdeal}, Three M t) ∧
      ∃ P : CuspSub M a, IsLiftUnr π P ∧ (∀ c, Pol c π → Pol c P) ∧ GlobalTheory.GalCut.Good l P ∧ ∀ R : Rel a, R.Tower → R E M π P
def BCTopL : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ), l.Prime →
    ∀ a : ℕ, 1 ≤ a → ∀ (π : CuspSub E a) (Z : Set (HeightOneSpectrum (𝓞 E))), Z.Finite →
    ∀ N : Subgroup (G E Ω), IsOpen (N : Set (G E Ω)) →
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsCMField M) (_ : Algebra M Ω) (_ : IsAlgClosure M Ω)
      (_ : Algebra E M) (_ : IsScalarTower E M Ω), GlobalTheory.AboveL.SolvDisj M N ∧
      Spl Ω M (Z ∪ {t | ((l : ℕ) : 𝓞 E) ∈ t.asIdeal}) ∧ SplTop M Z ∧ FieldOK l M ∧
      (∀ t ∈ Z ∪ {t | ((l : ℕ) : 𝓞 E) ∈ t.asIdeal}, Three M t) ∧
      ∃ P : CuspSub M a, IsLift π P ∧ (∀ c, Pol c π → Pol c P) ∧ GlobalTheory.GalCut.Good l P
def Quad1Sq : Prop :=
  ∀ (E Y Ω : Type) [Field E] [NumberField E] [Field Y] [NumberField Y] [IsCMField Y] [Field Ω] [Algebra E Y] [Algebra Y Ω]
    [IsAlgClosure Y Ω] (δ : Y), RealStep E Ω δ → ∀ T : Set (HeightOneSpectrum (𝓞 Y)), T.Finite →
    ∃ Q : QCM Y Ω, Step1 T Q ∧ SqFix Ω Y ↥Q.K
def Step0Sq : Prop :=
  ∀ (E Y Ω : Type) [Field E] [Field Y] [Field Ω] [Algebra E Y] [Algebra E Ω] [Algebra Y Ω] [IsScalarTower E Y Ω] (δ : Y),
    RealStep E Ω δ → SqFix Ω E Y
def AbStep : Prop :=
  ∀ (F Ω Y M : Type) [Field F] [Field Ω] [Algebra F Ω] [Field Y] [Algebra Y Ω] [Field M] [Algebra M Ω], SqFix Ω Y M →
    Ab F Ω Y → Ab F Ω M
def AbGal : Prop :=
  ∀ (E Ω M : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] [Field M] [NumberField M] [Algebra M Ω]
    [Algebra E M] [IsScalarTower E M Ω], Ab E Ω M → IsAbelianGalois E M ∧ IsSolvable (M ≃ₐ[E] M)
def SatAll (a : ℕ) : Rel a := fun K M _ _ _ _ _ _ _ π P =>
  ∀ (w : HeightOneSpectrum (𝓞 M)) (f : ℕ) (B : Multiset ℂˣ), normV w = normV (w.under (𝓞 K)) ^ f →
    (CG.mk π).HasSat (w.under (𝓞 K)) B → (CG.mk P).HasSat w (B.map (· ^ f))
def SatTower : Prop := RamSph → ∀ a : ℕ, 1 ≤ a → (SatAll a).Tower
end UpperTheory.Gal.AbelianGaloisNormality


