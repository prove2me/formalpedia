-- Prove2me | Definitions.hex_e7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamF
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_IsLamF
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T17:12:12.138436+00:00
-- url     : https://prove2.me/theorems/e7463daf-04af-5079-b863-86602cf34386
-- title:
--   Is Lam F
-- statement:
--   Definitions and structural lemmas for Is Lam F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsLamF.lean

import Mathlib
import Definitions.hex_ff.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenfunctionalZeroProjection
import Definitions.hex_8b.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HtCoIOfEq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_79.hex_9a.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_per
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_a1.Thm_GlobalTheory_ChooseForms_single
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_NewPrime_IsChar_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open GlobalTheory.KZ GlobalTheory.Glue
namespace GlobalTheory.LambdaValuationPowers
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} {l : ℕ} [Fact l.Prime]
def IsLamF (X : Tower Ω ε) (A : ValuationSubring Ω) (N w : ℕ) (j : Ω →+* Qbar l) (pr : X.Fn l → Fin 2 → Qbar l) (c : Coef l)
    (lam : (ℕ → Qbar l) →ₗ[Qbar l] Qbar l) : Prop :=
  GlobalTheory.KummerEisensteinGalois.FinSupp lam ∧ (∀ i : ℕ, FixIc c (lam (Pi.single i 1))) ∧
    ∃ (cL : ℕ) (per : ℕ → Qbar l), (∀ n, ‖per n‖ = 1 ∧ Cg n (per (n + 1)) (per n) ∧ FixIc c (per n)) ∧
      ∀ (n : ℕ), cL ≤ n → ∀ (b : X.Fn l), b ∈ X.B N l w → ∀ φ : HahnSeries ℚ Ω, IsThB X A N l n b φ →
        Cg (n - cL) (lam (GlobalTheory.KummerEisensteinGalois.seqN 1 j φ)) (per n * pr b 1)
end GlobalTheory.LambdaValuationPowers


