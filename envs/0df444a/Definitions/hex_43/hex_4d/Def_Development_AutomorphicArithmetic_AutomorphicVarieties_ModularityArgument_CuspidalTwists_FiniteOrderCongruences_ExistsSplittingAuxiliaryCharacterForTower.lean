-- Prove2me | Definitions.hex_43.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_ExistsSplittingAuxiliaryCharacterForTower
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_ExistsSplittingAuxiliaryCharacterForTower
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T03:41:34.660056+00:00
-- url     : https://prove2.me/theorems/434d83c1-384f-5651-8cac-fdd5d286f9bd
-- title:
--   Exists Splitting Auxiliary Character For Tower
-- statement:
--   Definitions and structural lemmas for Exists Splitting Auxiliary Character For Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/ExistsSplittingAuxiliaryCharacterForTower.lean

import Definitions.hex_e4.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_OverOf4
import Definitions.hex_8c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_TwistIne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_1c.hex_53.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toB
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_ThetaConj_CjF_bar
import Theorems.hex_2e.hex_3d.Thm_GlobalTheory_ThetaConj_GalRel_bar
import Theorems.hex_38.hex_63.Thm_UpperTheory_V_Cu_AutomorphyRankFour_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open UpperTheory.V.Cu
open scoped Matrix
namespace UpperTheory.V.Cu2
def ExistsSplittingAuxiliaryCharacterForTower : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (c : Coef l) (D : Raw Ω c) (T₀ : Tower D), Ctx3 D →
    Four T₀ → ∃ (N w : ℕ) (θ : G ℚ Ω →* (Qbar l)ˣ), SlopeTestRemainingChoices N w θ ∧ SplitAt N w (toB (phi D T₀.pr)) ∧ T₀.Splits w
def PhiFacts : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (c : Coef l) (D : Raw Ω c) (T₀ : Tower D), Ctx3 D →
    T₀.Ok → Four T₀ → phi D T₀.pr D.cc = -1 ∧ Even D.e ∧ ∀ k : ℕ, 1 ≤ k → k - 1 ≡ D.e [MOD l - 1] →
      Raw.bar (Phi D T₀.pr k) (resQ T₀.F T₀.g0) ^ 2 ≠ 1 ∧
      ∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → ∃ s ∈ Dec (F := ℚ) A, Raw.bar (Phi D T₀.pr k) s ≠ 1
def ModEx4 : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (c : Coef l) (D : Raw Ω c)
    (pr : Bool) (θ : G ℚ Ω →* (Qbar l)ˣ) (k : ℕ), 1 ≤ k → ∀ ρ, EisRep ι (toB (phi D pr)) θ k ρ →
    (∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → ∃ s ∈ Dec (F := ℚ) A, Raw.bar (Phi D pr k) s ≠ 1) →
    ∀ g0, Raw.bar (Phi D pr k) g0 ≠ 1 → ∀ c₀ : Coef l, ∃ (c₁ : Coef l) (h : c.O ≤ c₁.O) (ρ₁ : G ℚ Ω →* M2 c₁.O)
      (x : ValuationSubring Ω → c₁.O), c₀.O ≤ c₁.O ∧ Mod4 D pr θ k g0 ρ h ρ₁ x
end UpperTheory.V.Cu2
end


