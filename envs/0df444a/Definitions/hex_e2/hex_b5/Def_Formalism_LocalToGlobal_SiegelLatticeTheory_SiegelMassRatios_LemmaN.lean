-- Prove2me | Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T06:46:08.458+00:00
-- url     : https://prove2.me/theorems/e2b5d1ba-e116-5b56-b77d-dd32e48704bf
-- title:
--   Lemma N
-- statement:
--   Definitions and structural lemmas for Lemma N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/LemmaN.lean

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.LemmaN
open NumberField IsDedekindDomain Ideal
abbrev OP (E : Type) [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) : Type :=
  P.adicCompletionIntegers E
def red {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (OP E P)) :
    Matrix (Fin N) (Fin N) (IsLocalRing.ResidueField (OP E P)) :=
  M.map (IsLocalRing.residue (OP E P))
def Unram (E : Type) [Field E] [NumberField E] (p : ℕ) : Prop :=
  ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})], Q.ramificationIdx ℤ = 1
def LemmaNa : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (p : ℕ), p.Prime → 3 ≤ p → Unram E p →
  ∀ (P : HeightOneSpectrum (𝓞 E)), (p : 𝓞 E) ∈ P.asIdeal →
  ∀ (N : ℕ) (β : GL (Fin N) (OP E P)), IsOfFinOrder β →
    red (β : Matrix (Fin N) (Fin N) (OP E P)) = 1 → β = 1
def LemmaNb : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (p : ℕ), p.Prime → 3 ≤ p → Unram E p →
  ∀ (P : HeightOneSpectrum (𝓞 E)), (p : 𝓞 E) ∈ P.asIdeal →
  ∀ (N : ℕ) (β : GL (Fin N) (OP E P)), IsOfFinOrder β →
    IsNilpotent (red (β : Matrix (Fin N) (Fin N) (OP E P)) - 1) →
    ∃ t : ℕ, orderOf β = p ^ t
def IsProP (p : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] : Prop :=
  IsTopologicalGroup Q ∧ T2Space Q ∧ CompactSpace Q ∧ TotallyDisconnectedSpace Q ∧
    ∀ U : OpenNormalSubgroup Q, ∃ k : ℕ, (U.toOpenSubgroup : Subgroup Q).index = p ^ k
def LemmaNc : Prop :=
  ∀ (Γ : Type) [Group Γ] (β : Γ), IsOfFinOrder β →
  ∀ (g₁ g₂ : ℕ), g₁.Prime → g₂.Prime → g₁ ≠ g₂ → 3 ≤ g₁ → 3 ≤ g₂ →
  ∀ (Q₁ : Type) [Group Q₁] [TopologicalSpace Q₁], IsProP g₁ Q₁ →
  ∀ (Q₂ : Type) [Group Q₂] [TopologicalSpace Q₂], IsProP g₂ Q₂ →
  ∀ (f₁ : Γ →* Q₁) (f₂ : Γ →* Q₂), Function.Injective f₁ → Function.Injective f₂ →
    β = 1
def LemmaNcGlob : Prop :=
  ∀ (E V : Type) [Field E] [NumberField E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V] (L : Submodule (𝓞 E) V),
    Submodule.IsLattice E L →
  ∀ (β : V ≃ₗ[E] V), IsOfFinOrder β →
  ∀ (g₁ g₂ : ℕ), g₁.Prime → g₂.Prime → g₁ ≠ g₂ → 3 ≤ g₁ → 3 ≤ g₂ →
    (∀ PP : Ideal (𝓞 E), PP.IsPrime → (g₁ : 𝓞 E) ∈ PP → Formalism.L2.Col.UnipMod PP L β) →
    (∀ PP : Ideal (𝓞 E), PP.IsPrime → (g₂ : 𝓞 E) ∈ PP → Formalism.L2.Col.UnipMod PP L β) →
    β = 1
end Formalism.L2.SG.LemmaN


