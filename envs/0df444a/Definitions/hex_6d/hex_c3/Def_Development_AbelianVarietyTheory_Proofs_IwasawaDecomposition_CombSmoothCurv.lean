-- Prove2me | Definitions.hex_6d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombSmoothCurv
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombSmoothCurv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:21:40.757424+00:00
-- url     : https://prove2.me/theorems/6dc35f65-cebf-5759-a9fe-cad2c0bb5ac0
-- title:
--   Comb Smooth Curv
-- statement:
--   Definitions and structural lemmas for Comb Smooth Curv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CombSmoothCurv.lean

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShFam.CombCurv
open ReciprocityTheory.L2DbarEstimates
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ}
variable {ι : Type} [Fintype ι]
end GlobalTheory.ShFam.CombCurv
namespace GlobalTheory.ShFam.CombCurv
section Comb
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {ι : Type} [Fintype ι]
  (ρ : ι → Adl (cxSt F) Y) (t : ι → ℚ) (g : ∀ σ, Pts Y σ → ℝ) (σ : F →+* ℂ)
end Comb
end GlobalTheory.ShFam.CombCurv
namespace GlobalTheory.ShFam.CombCurv
section Main
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {ι : Type} [Fintype ι]
  (ρ : ι → Adl (cxSt F) Y) (t : ι → ℚ) (g : ∀ σ, Pts Y σ → ℝ) (σ : F →+* ℂ)
def nbhd (y₀ : Pts Y σ) : Set (Pts Y σ) := ⋂ i, Var.eqnSet σ (ρ i).D (eqn (ρ i).D (under y₀))
def wtNear (y₀ z : Pts Y σ) : ℝ :=
  ∑ i, (combNum ρ t i : ℝ) * (Var.Met.wt ((ρ i).m σ) (eqn (ρ i).D (under y₀)) z +
    2 * ((ρ i).n : ℕ) * (ρ i).ci (InfinitePlace.mk σ)) + 2 * ((combDen ρ t : ℕ) : ℝ) * g σ z
variable {ρ g σ}
end Main
end GlobalTheory.ShFam.CombCurv
namespace GlobalTheory.ShFam.CombCurv
section Curv
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {ι : Type} [Fintype ι]
  {ρ : ι → Adl (cxSt F) Y} (t : ι → ℚ) {g : ∀ σ, Pts Y σ → ℝ} {σ : F →+* ℂ}
end Curv
end GlobalTheory.ShFam.CombCurv
namespace GlobalTheory.ShFam.CombCurv
end GlobalTheory.ShFam.CombCurv


