-- Prove2me | Definitions.hex_9c.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ConjInv
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ConjInv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:46:11.99191+00:00
-- url     : https://prove2.me/theorems/9cfac75b-6bba-5391-9045-54880bd84daf
-- title:
--   Conj Inv
-- statement:
--   Definitions and structural lemmas for Conj Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/ConjInv.lean

import Definitions.hex_08.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SplitAt
import Definitions.hex_57.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
import Definitions.hex_d8.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_IsotypQuot
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
namespace UpperTheory.ConvolutionTheory.RankTwoDescent
def UU : Set (A ℚ)ˣ := {t | (t : A ℚ).1 = 1 ∧ ∀ v : H.P ℚ, Valued.v (H.cp v (t : A ℚ)) = 1}
structure UMeas where
  υ : Measure (IdeleGroup ℚ)
  prob : IsProbabilityMeasure υ
  supp : υ UUᶜ = 0
  inv : ∀ t ∈ UU, υ.map (fun x : IdeleGroup ℚ => (t * x : (A ℚ)ˣ)) = υ
variable {E : Type} [Field E] [NumberField E]
variable (E) in

def em : GL (Fin 2) (A ℚ) →* GL (Fin 2) (A E) := Matrix.GeneralLinearGroup.map (AdeleBaseChange.adeleMap ℚ E)
def Per (M : Meas ℚ) (U : UMeas) (χ : HChar ℚ) (φ : GL (Fin 2) (A E) → ℂ) : ℂ :=
  ∫ t, ((χ.1 t : ℂˣ) : ℂ) * ∫ g in M.D, φ (em E (gl g * dM t)) ∂M.μ ∂U.υ
variable [IsTotallyComplex E]
def Tr (P : CuspSub E 2) : Submodule ℂ (GL (Fin 2) (A E) → ℂ) :=
  Submodule.span ℂ {φ | ∃ f ∈ P.V, ∃ h, φ = fun g => f.1 (g * h)}
def CenN (P : CuspSub E 2) (ω : HChar ℚ) : Prop :=
  ∀ f ∈ P.V, ∀ z g, f.1 (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) = ((ω.1 (ideleNorm ℚ E z) : ℂˣ) : ℂ) * f.1 g
def ConjInv (P : CuspSub E 2) : Prop :=
  ∀ᶠ w : H.P E in cofinite, ∀ w' : H.P E, w'.under (𝓞 ℚ) = w.under (𝓞 ℚ) → ∃ B, (CG.mk P).HasSat w B ∧ (CG.mk P).HasSat w' B
def NoPer (M : Meas ℚ) (U : UMeas) (χ : HChar ℚ) (P : CuspSub E 2) : Prop :=
  ∀ f ∈ P.V, ∀ h, Per M U χ (fun g => f.1 (g * h)) = 0
def UMeasEx : Prop := Nonempty UMeas
def CenEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E], Module.finrank ℚ E = 2 → ∀ P : CuspSub E 2, ConjInv P →
    ∃ ω : HChar ℚ, CenN P ω
def AsaiNV : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (_ : Dat ℚ E) (M : Meas ℚ) (U : UMeas) (P : CuspSub E 2) (ω η : HChar ℚ),
    ConjInv P → CenN P ω → (∀ a, ‖((ω.1 a : ℂˣ) : ℂ)‖ = 1) → IsQuadCharOf E η → ¬ (NoPer M U ω⁻¹ P ∧ NoPer M U (ω * η)⁻¹ P)
end UpperTheory.ConvolutionTheory.RankTwoDescent
end


