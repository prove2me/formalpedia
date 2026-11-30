-- Prove2me | Definitions.hex_f2.hex_73.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_RealParabolicDecomposition
-- name    : CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_RealParabolicDecomposition
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:56:17.823214+00:00
-- url     : https://prove2.me/theorems/f273ea31-6650-5ab6-aba7-856797742238
-- title:
--   Real Parabolic Decomposition
-- statement:
--   Definitions and structural lemmas for Real Parabolic Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/RealParabolicDecomposition.lean

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped ComplexOrder
noncomputable section
namespace CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.REAL
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ} {W : Submodule ℂ (Fin n → ℂ)}
def Sc (J : Matrix (Fin n) (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) (l m : ℂ) (g : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ w ∈ W, g *ᵥ w = l • w) ∧ (∀ z ∈ perp J W, g *ᵥ z - z ∈ W) ∧ ∀ z, g *ᵥ z - m • z ∈ perp J W
def IsPr (W : Submodule ℂ (Fin n → ℂ)) (p : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  pᴴ = p ∧ (∀ z, p *ᵥ z ∈ W) ∧ ∀ w ∈ W, p *ᵥ w = w
def am (J p : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + ((Real.exp t - 1 : ℝ) : ℂ) • p + ((Real.exp (-t) - 1 : ℝ) : ℂ) • (J * p * J)
section Am
variable {ε : Fin n → Bool} {p : Matrix (Fin n) (Fin n) ℂ}
end Am
end CompanionTheory.D.gk.RF


