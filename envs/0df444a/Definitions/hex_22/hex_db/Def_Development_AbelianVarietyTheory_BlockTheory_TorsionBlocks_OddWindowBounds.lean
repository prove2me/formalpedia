-- Prove2me | Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_OddWindowBounds
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_OddWindowBounds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T03:48:55.40914+00:00
-- url     : https://prove2.me/theorems/22db33f2-10c6-4afa-a037-5b7a6dedbec3
-- title:
--   Odd Window Bounds
-- statement:
--   Definitions and structural lemmas for Odd Window Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/OddWindowBounds.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.OddWindowBounds
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.BasicNotions ReciprocityTheory.Gal
def eFactor {L : Type} [Field L] (q : ℕ) (s : ℤ) (Y : Lˣ) : L :=
  (1 - (Y : L) * (q : L) ^ (-s)) * (1 - ((Y⁻¹ : Lˣ) : L) * (q : L) ^ (-s)) +
    ((q : L) - 1) * (q : L) ^ (-(2 * s))
example : eFactor (L := ℚ) 3 1 1 = 2 / 3 := by
  norm_num [eFactor]
def bigN (R : Ranks) : ℕ := R.k + R.m * (R.t + (R.r + 6) + 1)
def UnramAt {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {A' : Type} [Group A']
    (φ : G E Ω →* A') (v : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Ine (F := E) A, φ σ = 1
section Record
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂} (X : NTw R H what₂ LL0 N)
def Admissible (i : X.Tw) (lam : X.abelian₂ i) (Q : Finset (PlE H)) : Prop :=
  ∀ P ∈ Q, IsSplitPl H P ∧ (∀ P', IsConjPl H P P' → P' ∈ Q) ∧
    P ∉ placesOver H.E (X.l i) ∧ UnramAt (X.lamG i lam) P
def evalTh (i : X.Tw) (lam : X.abelian₂ i) (Q : Finset (PlE H)) {L : Type} [Field L]
    (φ : FractionRing (X.O i) →+* L) (ψ : X.RCG i Q →* Lˣ) : L :=
  ∑ x : X.RCG i Q, φ (X.th i Q lam x) * (ψ x : L)
def lamPsi (i : X.Tw) (lam : X.abelian₂ i) (Q : Finset (PlE H)) {L : Type} [Field L]
    (φ : FractionRing (X.O i) →+* L) (ψ : X.RCG i Q →* Lˣ) : G H.E N.Om →* Lˣ :=
  ((Units.map (φ.comp (algebraMap (X.O i) (FractionRing (X.O i)))).toMonoidHom).comp
    (X.lamG i lam)) * ψ.comp (X.art i Q)
open Classical in

def RelAt (i : X.Tw) (lam : X.abelian₂ i) (s : ℤ) : Prop :=
  ∀ Q : Finset (PlE H), Admissible X i lam Q →
  ∀ P ∈ Q, ∀ P' : PlE H, IsConjPl H P P' →
  ∀ (L : Type) [Field L] (φ : FractionRing (X.O i) →+* L) (ψ : X.RCG i Q →* Lˣ),
    UnramAt (ψ.comp (X.art i Q)) P → UnramAt (ψ.comp (X.art i Q)) P' →
    ∃ ψ' : X.RCG i (Q \ {P, P'}) →* Lˣ,
      ψ'.comp (X.res i Q (Q \ {P, P'}) Finset.sdiff_subset) = ψ ∧
      ∀ A : ValuationSubring N.Om, IsPlaceOver A P →
      ∀ σ : G H.E N.Om, IsFrob (F := H.E) A (normV P) σ →
        evalTh X i lam Q φ ψ =
          eFactor (normV P) s (lamPsi X i lam Q φ ψ σ⁻¹) * evalTh X i lam (Q \ {P, P'}) φ ψ'
def DistRel : Prop :=
  ∀ (i : X.Tw) (lam : X.abelian₂ i), ∃ s : ℤ, X.s2 i lam = 2 * s ∧ 1 ≤ s ∧ s ≤ (bigN R : ℤ) + 1 ∧
    RelAt X i lam s
end Record
def ToricDistribution (D : D7) : Prop := DistRel D.ntw
end GlobalTheory.IndefiniteRowSideFullHecke.OddWindowBounds
end


