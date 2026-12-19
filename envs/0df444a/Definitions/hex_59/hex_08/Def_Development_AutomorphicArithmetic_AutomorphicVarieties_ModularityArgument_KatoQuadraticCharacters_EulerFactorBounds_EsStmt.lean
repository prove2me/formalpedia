-- Prove2me | Definitions.hex_59.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_EsStmt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_EsStmt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T18:13:08.623452+00:00
-- url     : https://prove2.me/theorems/5908de3b-8dce-5b6c-bd58-0acaf0bda43a
-- title:
--   Es Stmt
-- statement:
--   Definitions and structural lemmas for Es Stmt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/EsStmt.lean

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KZ.ES UpperTheory.Kd.K4
open scoped Matrix MatrixGroups
namespace UpperTheory.V.Z.Kato.Nb
def SEsLev : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N w : ℕ), 1 ≤ N →
    ∀ b ∈ X.BSet N l w, ∀ n : ℕ, (∀ u u' : Fin 2 → ℤ_[l], (∀ i, (l : ℤ_[l]) ^ n ∣ u i - u' i) →
      AdicCompletion.eval (idl l) (X.Kl l) n (b u - b u') = 0) ∧ (∀ (t : ℤ_[l]) u, b (t • u) = t ^ w • b u) ∧
      ∀ u, ∃ (k : ℕ) (F : X.Kˣ), n ≤ k ∧ F ∈ X.Un (l ^ n) ∧ ES.Lev X (6 * l * N * l ^ k) (F : X.K) ∧ Rep X l n F ((4 : ℤ_[l]) • b u)
def SEsFrob : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (v : Pl) (B : ValuationSubring Ω) (σ : G ℚ Ω),
    (normV v).Prime → normV v ≠ l → IsPlaceOver B v → IsFrob B (normV v) σ →
      FrobV B (normV v) σ ∧ (cyclotomicCharacter Ω l σ.toRingEquiv : ℤ_[l]) = (normV v : ℕ)
def SEsT : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N w q M : ℕ), 1 ≤ N →
    q.Prime → Nat.Coprime q (l * N) → Nat.Coprime q M → l * N ∣ M → ∀ γ : SL(2, ℤ), DiagMod M q γ → ∀ b ∈ X.BSet N l w,
      X.heckeT N l q b = (∑ j ∈ Finset.range q, X.act l !![1, (j * M : ℤ); 0, (q : ℤ)] b) +
        X.act l ((γ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1]) b ∧
      ∀ s, X.diam N l q (X.galB l s b) = X.galB l s (X.act l (γ : Matrix (Fin 2) (Fin 2) ℤ) b)
def SEs : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), l ≠ 2 → ∀ (N w : ℕ),
    1 ≤ N → ∃ S0 : Finset ℕ, ∀ (v : Pl) (B : ValuationSubring Ω) (σ : G ℚ Ω), normV v ∉ S0 → (normV v).Prime →
      IsPlaceOver B v → IsFrob B (normV v) σ → ∀ b ∈ X.B N l w,
        X.heckeT N l (normV v) b = X.galB l σ b + ((normV v : ℤ_[l]) ^ (w + 1)) • X.diam N l (normV v) (X.galB l σ⁻¹ b)
end UpperTheory.V.Z.Kato.Nb
end


