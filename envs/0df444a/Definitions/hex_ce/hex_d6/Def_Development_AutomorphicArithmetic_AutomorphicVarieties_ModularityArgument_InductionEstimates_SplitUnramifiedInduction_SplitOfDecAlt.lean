-- Prove2me | Definitions.hex_ce.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SplitUnramifiedInduction_SplitOfDecAlt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SplitUnramifiedInduction_SplitOfDecAlt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:34:28.83147+00:00
-- url     : https://prove2.me/theorems/ced6eb15-3654-5f8c-84d3-99f73f131c90
-- title:
--   Split Of Dec Alt
-- statement:
--   Definitions and structural lemmas for Split Of Dec Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SplitUnramifiedInduction/SplitOfDecAlt.lean

import Definitions.hex_57.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriHeckeInjectivity_HeckeInj
import Definitions.hex_de.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SignAgreement_ExistsCompositumWithPrimeDegreeGalois
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Ws UpperTheory.V.Base
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E
def SplitOfDec : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω] [Algebra M Ω]
    [IsScalarTower K M Ω] [IsAlgClosure M Ω] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)),
    (∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ s ∈ Dec (F := K) A, ∀ x : M, s (algebraMap M Ω x) = algebraMap M Ω x) →
      UpperTheory.ConvolutionTheory.GM.Split M v
def UnrOfIne : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω] [Algebra M Ω]
    [IsScalarTower K M Ω] [IsAlgClosure M Ω] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)),
    (∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ s ∈ Ine (F := K) A, ∀ x : M, s (algebraMap M Ω x) = algebraMap M Ω x) →
      UpperTheory.ConvolutionTheory.GM.Unr M v
def SphOfUnr : Prop :=
  ∀ (M Ω : Type) [Field M] [NumberField M] [IsCMField M] [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (l : ℕ) [Fact l.Prime]
    (ι : Qbar l ≃+* ℂ) (n : ℕ), 1 ≤ n → ∀ (r : G M Ω →* GL (Fin n) (Qbar l)) (π : CuspSub M n), Continuous r → Sol.Pol ι r →
    (CG.mk π).IsRegAlg → AttC ι r π → ∀ w : HeightOneSpectrum (𝓞 M), ((l : ℕ) : 𝓞 M) ∉ w.asIdeal →
    ∀ A : ValuationSubring Ω, IsPlaceOver A w → (∀ s ∈ Ine (F := M) A, r s = 1) → ∃ B, (CG.mk π).HasSat w B
def PolMix : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (k₀ : IntermediateField ℚ Ω) [NumberField k₀]
    [IsTotallyReal k₀] (ι : Qbar l ≃+* ℂ) (x : G ℚ Ω →* (Qbar l)ˣ) (k t : ℕ) (r : G k₀ Ω →* GL (Fin 2) (Qbar l)),
    S2.MixDat k₀ ι x k t r → (∃ m : ℕ, 0 < m ∧ x ^ m = 1) → Sol.Pol ι r
def IndAutCs : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M] [Field Ω]
    [Algebra K M] [Algebra K Ω] [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure M Ω], Module.finrank K M = 2 →
    ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (π : CuspSub M 2) (r : G M Ω →* GL (Fin 2) (Qbar l)), AttC ι r π → Z.Bc.MixWtC K π →
    SplitBad K π → ∀ R : G K Ω →* GL (Fin 4) (Qbar l), IsSSRep R → Z.Bc.IndCh (galEmb K M Ω) r R → IsAutC ι R
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E


