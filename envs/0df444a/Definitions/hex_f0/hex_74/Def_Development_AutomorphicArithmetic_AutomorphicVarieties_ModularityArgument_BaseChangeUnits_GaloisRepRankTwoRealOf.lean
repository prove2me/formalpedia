-- Prove2me | Definitions.hex_f0.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_GaloisRepRankTwoRealOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_GaloisRepRankTwoRealOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:11:31.0294+00:00
-- url     : https://prove2.me/theorems/f074c784-f516-50f8-8f35-849a78a96324
-- title:
--   Galois Rep Rank Two Real Of
-- statement:
--   Definitions and structural lemmas for Galois Rep Rank Two Real Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/BaseChangeUnits/GaloisRepRankTwoRealOf.lean

import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Published
namespace UpperTheory.V.Z.Bc
instance factTwo : Fact ((2 : ℕ) = 2) := ⟨rfl⟩
def GaloisRepRankTwoReal : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ) [Fact (a = 2)], 1 ≤ a →
    ∀ (π : TR.CuspSub F a) (χ : HChar F), π.IsRegAlg → π.Polarized χ →
      ∃ (r : G F Ω →* GL (Fin a) (Qbar l)) (wt : ℤ) (HT : (F →+* Qbar l) → Multiset ℤ), IsGalRepOfR π ι r wt HT
def QuadBC2 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E],
    Module.finrank F E = 2 → ∀ π : TR.CuspSub F 2, π.IsRegAlg →
      (∃ η : HChar F, IsQuadCharOf E η ∧ IsoTwist π η) ∨ ∃ P : CuspSub E 2, IsBC π P
end UpperTheory.V.Z.Bc


