-- Prove2me | Definitions.hex_30.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_ChiFixAlt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_ChiFixAlt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T18:26:30.664071+00:00
-- url     : https://prove2.me/theorems/305cbe47-15ce-5a70-8f8a-6818465aba35
-- title:
--   Chi Fix Alt
-- statement:
--   Definitions and structural lemmas for Chi Fix Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/ChiFixAlt.lean

import Definitions.hex_e2.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_ThickFrames
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.CyclotomicQExpansion GlobalTheory.KummerEisensteinGalois GlobalTheory.K4 GlobalTheory.LambdaValuationPowers
open scoped Matrix MatrixGroups TensorProduct
namespace UpperTheory.V.Z.Kato.Joint
def smZ {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime] (d₀ : ℕ) (hd₀ : Nat.Coprime d₀ l)
    (Z : ∀ r : ℕ, G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l) (r : ℕ) (s : G ℚ Ω) (y : (ZMod (l ^ r))ˣ) : Qbar l :=
  Z r s y - (d₀ : Qbar l) * Z r s (y * ZMod.unitOfCoprime d₀ (Nat.Coprime.pow_right r hd₀))
def SmSys : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : R2 Ω l) (c : Coef l) (y : G ℚ Ω → Fin 2 → Qbar l) (S' : Finset Pl)
    (A : ValuationSubring Ω) (ν : G ℚ Ω → (Qbar l)ˣ) (Z : ∀ r : ℕ, G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l) (e : ℕ) (ψ : ZMod l → Qbar l)
    (d₀ : ℕ) (hd₀ : Nat.Coprime d₀ l), (d₀ : ZMod l) = 1 → (∀ x, ‖ψ x‖ ≤ 1) → Sys W c y S' → IwSys2 c A ν Z →
    SpLink A e (chiK l ψ) Z y →
    Sys W c (fun s => (1 - (d₀ : Qbar l) ^ (e + 1)) • y s) S' ∧ IwSys2 c A ν (smZ d₀ hd₀ Z) ∧
      SpLink A e (chiK l ψ) (smZ d₀ hd₀ Z) fun s => (1 - (d₀ : Qbar l) ^ (e + 1)) • y s
def ChiFix : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (N : ℕ) (χ : DirichletCharacter ℂ N) (χd : ℕ → ℤ_[l]),
    (∀ d : ℕ, d.Coprime N → ι (algebraMap ℚ_[l] (Qbar l) (χd d : ℚ_[l])) = χ d) →
    ∃ χ' : ℕ → ℤ_[l], (∀ d : ℕ, d.Coprime N → χ' d = χd d) ∧ (∀ d : ℕ, Nat.Coprime d N → IsUnit (χ' d)) ∧
      (∀ a b : ℕ, χ' (a * b) = χ' a * χ' b) ∧ ∀ a b : ℕ, a % N = b % N → χ' a = χ' b
end UpperTheory.V.Z.Kato.Joint
end


