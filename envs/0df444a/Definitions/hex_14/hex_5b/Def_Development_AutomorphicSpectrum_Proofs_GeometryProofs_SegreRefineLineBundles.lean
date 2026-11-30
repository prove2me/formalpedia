-- Prove2me | Definitions.hex_14.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreRefineLineBundles
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreRefineLineBundles
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:09:59.606677+00:00
-- url     : https://prove2.me/theorems/145bb565-8e15-465b-a8e5-4218175c6e82
-- title:
--   Segre Refine Line Bundles
-- statement:
--   Definitions and structural lemmas for Segre Refine Line Bundles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SegreRefineLineBundles.lean

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_cd.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeChartSpanStatement
import Definitions.hex_73.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsCoordTieStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.ExtraBlocks
section Charts
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {κ : Type} {x : κ → Ω} {Λ : Lat ξ Ω} {d n : ℕ} {z : Fin n → Ω}
end Charts
section Blocks
variable {K A : Type} (J : K → Type) (κ : Type) (n : A → ℕ)
def BJ : K ⊕ Option A → Type
  | .inl k => J k
  | .inr none => κ
  | .inr (some a) => Fin (n a)
def fintypeBJ [∀ k, Fintype (J k)] [Fintype κ] : ∀ k, Fintype (BJ J κ n k)
  | .inl k => inferInstanceAs (Fintype (J k))
  | .inr none => inferInstanceAs (Fintype κ)
  | .inr (some a) => inferInstanceAs (Fintype (Fin (n a)))
def blockCo {Ω : Type} (y : (Σ k, J k) → Ω) (x : κ → Ω) (z : ∀ a, Fin (n a) → Ω) :
    (Σ k, BJ J κ n k) → Ω
  | ⟨.inl k, j⟩ => y ⟨k, j⟩
  | ⟨.inr none, c⟩ => x c
  | ⟨.inr (some a), l⟩ => z a l
def blockDeg [DecidableEq A] (d : A → ℕ) (a : A) : K ⊕ Option A → ℤ
  | .inl _ => 0
  | .inr none => -(d a : ℤ)
  | .inr (some a') => if a' = a then 1 else 0
def blockEquiv : ((k : K ⊕ Option A) → BJ J κ n k) ≃ κ × (((k : K) → J k) × ((a : A) → Fin (n a))) where
  toFun c := (c (.inr none), (fun k => c (.inl k), fun a => c (.inr (some a))))
  invFun t := fun k => match k with
    | .inl k => t.2.1 k
    | .inr none => t.1
    | .inr (some a) => t.2.2 a
  left_inv c := by funext k; rcases k with k | _ | a <;> rfl
  right_inv t := rfl
variable {J κ n} {Ω : Type} [Field Ω] [Fintype K] [Fintype A]
end Blocks
end GlobalTheory.CompanionTheory.Ar.ExtraBlocks


