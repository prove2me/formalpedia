-- Prove2me | Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:17:47.461679+00:00
-- url     : https://prove2.me/theorems/e2343c6c-66e6-57fc-8a7a-354f12e1729c
-- title:
--   Generic Finite Maps
-- statement:
--   Definitions and structural lemmas for Generic Finite Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GenericFiniteMaps.lean

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_34.hex_16.Thm_GlobalTheory_VB_natCast_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
namespace GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
section Defs
variable (k : Type) [Field k] (T : Scheme.{0}) [Algebra k Γ(T, ⊤)]
structure IsProjSurface : Prop where

  isIntegral : IsIntegral T

  dim_eq : topologicalKrullDim T = 2

  isProjOver : IsProjOver (strHom k T)
variable {T} in

def degCh2 [IsIntegral T] (E : T.Modules) : ℚ :=
  ((chi k E : ℚ) + (chi k (dual E) : ℚ)) / 2 - (genRank E : ℚ) * (chi k (structureModule T) : ℚ)
variable [IsIntegral T]
def AdditiveLaw : Prop :=
  ∀ (S : ShortComplex T.Modules), S.ShortExact → ∀ r₁ r₂ r₃ : ℕ,
    IsVB S.X₁ r₁ → IsVB S.X₂ r₂ → IsVB S.X₃ r₃ →
      degCh2 k S.X₂ = degCh2 k S.X₁ + degCh2 k S.X₃
def DualLaw : Prop :=
  ∀ (E : T.Modules) (r : ℕ), IsVB E r → degCh2 k (dual E) = degCh2 k E
def FrobeniusLaw (p : ℕ) [Fact p.Prime] [CharP k p] : Prop :=
  ∀ (E : T.Modules) (r : ℕ), IsVB E r →
    degCh2 k ((frobPull p (natCast_eq_zero T p k)).obj E) = (p : ℚ) ^ 2 * degCh2 k E
end Defs
def Statement : Prop :=
  ∀ (k : Type) [Field k] (T : Scheme.{0}) [Algebra k Γ(T, ⊤)] [IsIntegral T], IsProjSurface k T →
    AdditiveLaw k T ∧ DualLaw k T ∧ ∀ (p : ℕ) [Fact p.Prime] [CharP k p], FrobeniusLaw k T p
def StatementPrimeField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : Scheme.{0}) [Algebra (ZMod p) Γ(T, ⊤)] [IsIntegral T],
    IsProjSurface (ZMod p) T →
      AdditiveLaw (ZMod p) T ∧ DualLaw (ZMod p) T ∧ FrobeniusLaw (ZMod p) T p
inductive HasFlag {T : Scheme.{0}} : T.Modules → List (LB T) → Prop

  | nil {E : T.Modules} (h : IsZero E) : HasFlag E []

  | cons {L : LB T} {l : List (LB T)} (S : ShortComplex T.Modules) (hS : S.ShortExact)
      (hL : L.IsLB) (e : S.X₃ ≅ toMod L) (h : HasFlag S.X₁ l) : HasFlag S.X₂ (L :: l)
structure IsGenFinite {T' T : Scheme.{0}} [IsIntegral T'] (ρ : T' ⟶ T) (d : ℕ) : Prop where

  isDominant : IsDominant ρ

  pos : 0 < d

  finrank_eq : letI := (ρ.stalkMap (genericPoint T')).hom.toAlgebra
    Module.finrank (T.presheaf.stalk (ρ (genericPoint T')))
      (T'.presheaf.stalk (genericPoint T')) = d
section Covers
variable (k : Type) [Field k] (T : Scheme.{0}) [Algebra k Γ(T, ⊤)] [IsIntegral T]
def PullbackLaw : Prop :=
  ∀ (T' : Scheme.{0}) [Algebra k Γ(T', ⊤)] [IsIntegral T'], IsProjSurface k T' →
    ∀ (ρ : T' ⟶ T) (d : ℕ), ρ ≫ strHom k T = strHom k T' → IsGenFinite ρ d →
      ∀ (E : T.Modules) (r : ℕ), IsVB E r →
        degCh2 k ((Scheme.Modules.pullback ρ).obj E) = d * degCh2 k E
def FlagLaw : Prop :=
  ∀ (E : T.Modules) (l : List (LB T)), HasFlag E l →
    degCh2 k E = (l.map fun L => (interNum k (structureModule T) ![L, L] : ℚ) / 2).sum
def FlagCoverExists : Prop :=
  ∀ (E : T.Modules) (r : ℕ), IsVB E r →
    ∃ (T' : Scheme.{0}) (_ : Algebra k Γ(T', ⊤)) (_ : IsIntegral T') (ρ : T' ⟶ T) (d : ℕ)
      (l : List (LB T')), IsProjSurface k T' ∧ ρ ≫ strHom k T = strHom k T' ∧ IsGenFinite ρ d ∧
        HasFlag ((Scheme.Modules.pullback ρ).obj E) l
end Covers
def CoverStatement : Prop :=
  ∀ (k : Type) [Field k] (T : Scheme.{0}) [Algebra k Γ(T, ⊤)] [IsIntegral T], IsProjSurface k T →
    PullbackLaw k T ∧ FlagLaw k T ∧ FlagCoverExists k T
section Checks
variable {k : Type} [Field k] {T : Scheme.{0}} [Algebra k Γ(T, ⊤)] {E F : T.Modules} {r : ℕ}
variable [IsIntegral T]
end Checks
end GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps


