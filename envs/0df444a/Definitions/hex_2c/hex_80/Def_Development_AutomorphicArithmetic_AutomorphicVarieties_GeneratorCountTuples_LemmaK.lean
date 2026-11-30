-- Prove2me | Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T12:55:29.606187+00:00
-- url     : https://prove2.me/theorems/2c8039a4-1337-4ea1-b85a-6204a39ba8a4
-- title:
--   Lemma K
-- statement:
--   Definitions and structural lemmas for Lemma K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/LemmaK.lean

import Definitions.hex_b0.hex_d1.Def_Formalism_GaloisCohomology_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology
namespace UpperTheory.V
def HasMuQ (l : ℕ) (L : Type) [Field L] : Prop := ∃ ζ : L, IsPrimitiveRoot ζ (if l = 2 then 4 else l)
def kBound (C : ℝ) (e n D : ℕ) : ℝ := Real.exp ((2 * (e : ℝ) * n) ^ C * Real.log (2 * (D : ℝ)))
def LemmaK (CK : ℝ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
    (D : LData L Ω l), IsTotallyComplex L → HasMuQ l L → ∀ e : ℕ, 1 ≤ e →
      Finite (H2 (zlTw D ((e : ℤ) + 1))) ∧
        Real.log (Nat.card (H2 (zlTw D ((e : ℤ) + 1)))) ≤ kBound CK e (Module.finrank ℚ L) (discr L).natAbs
end UpperTheory.V
end


