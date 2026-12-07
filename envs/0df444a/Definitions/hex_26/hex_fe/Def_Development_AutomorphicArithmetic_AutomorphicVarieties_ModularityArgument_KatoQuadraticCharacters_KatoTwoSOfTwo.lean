-- Prove2me | Definitions.hex_26.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_KatoTwoSOfTwo
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_KatoTwoSOfTwo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:54.898605+00:00
-- url     : https://prove2.me/theorems/26fe842b-fc64-512c-ac9b-fe9b07a42718
-- title:
--   Kato Two SOf Two
-- statement:
--   Definitions and structural lemmas for Kato Two SOf Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/KatoTwoSOfTwo.lean

import Definitions.hex_d5.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_KatoTwoOfUseN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV
namespace UpperTheory.V.Z.Kato
def SphAt {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (e : ℕ)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar l)) : Prop :=
  ∀ (M : ℕ) (φ : G ℚ Ω →* (Qbar l)ˣ), 1 ≤ M → KillsMu M φ →
    ∀ (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 ℚ)) (κ : Fin 2 → ↥(Dec (F := ℚ) A) →* (Qbar l)ˣ),
      IsPlaceOver A w → ((l : ℕ) : 𝓞 ℚ) ∈ w.asIdeal → IsFlagOn (tw W φ) (Dec (F := ℚ) A) κ →
      (∀ s : ↥(Dec (F := ℚ) A), (s : G ℚ Ω) ∈ Ine (F := ℚ) A →
        κ 0 s = cycBar ℚ Ω l s ^ (e : ℤ) ∧ κ 1 s = cycBar ℚ Ω l s ^ (-(e : ℤ))) →
      ∀ π : TR.CuspSub ℚ 2, π.IsRegAlg → AttR ι (tw W φ) π → ∃ B, π.HasSat w B
def KatoTwoS : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (K : Type) [Field K] [NumberField K] [Algebra K Ω]
    (e N : ℕ) (θ ψ : G ℚ Ω →* (Qbar l)ˣ) (W : G ℚ Ω →* GL (Fin 2) (Qbar l)), Used l Ω K e N θ ψ W →
    ∀ (ι : Qbar l ≃+* ℂ) (f : Af.Newform (2 * e + 1)), f.Att ι (Af.tw W (cycBar ℚ Ω l ^ (-(e : ℤ)))) → SphAt ι e W →
      Af.BlochKatoSelmerVanishes l (Loc.colRep (Af.tw W 1)) ∧ Af.BlochKatoSelmerVanishes l (Loc.colRep (Af.tw W θ))
end UpperTheory.V.Z.Kato


