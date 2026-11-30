-- Prove2me | Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
-- name    : GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:32:12.216061+00:00
-- url     : https://prove2.me/theorems/aa46ef7c-850b-43db-a306-bdae7ee33bb0
-- title:
--   Has Deriv At Comp Log
-- statement:
--   Definitions and structural lemmas for Has Deriv At Comp Log, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
noncomputable abbrev πσ : BanachRep FiltrationCocycleLiftCriterion H := BanachRep.ofUnitary σ
abbrev IsSm (v : H) : Prop := hGL2.IsSmoothVector (πσ σ) v
noncomputable abbrev dπ (X : gl2) (v : H) : H := hGL2.derivOp (πσ σ) X v
variable (l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ)
open Classical in

noncomputable def lT (x : H) : ℂ := if hx : IsSm σ x then l ⟨x, hx⟩ else 0
variable {σ l}
variable (σ l)
noncomputable def Wt (u : H) (t : ℝ) : ℂ := lT σ l (σ (aT t) u)
variable {σ l}
end GroundTheory.Automorphic.ArchWhittaker
namespace GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
noncomputable def Rop (σ : UnitaryRep FiltrationCocycleLiftCriterion H) (u : H) : H := dπ σ lH u + I • dπ σ lS u
noncomputable def Lop (σ : UnitaryRep FiltrationCocycleLiftCriterion H) (u : H) : H := dπ σ lH u - I • dπ σ lS u
end GroundTheory.Automorphic.ArchWhittaker
namespace GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H} {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
noncomputable def bT (β : ℂ) (t : ℝ) : ℂ := 2 * I * β * (Real.exp (2 * t) : ℂ)
section Whittaker
variable (hl : hGL2.IsSmoothContinuous (πσ σ) l) {ψ : ℝ → ℂ} {β : ℂ} (hψ : HasDerivAt ψ β 0)
  (hW : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
include hl hψ hW
end Whittaker
end GroundTheory.Automorphic.ArchWhittaker
namespace GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H} {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
end GroundTheory.Automorphic.ArchWhittaker
namespace GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
section Whittaker
variable {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
  (hl : hGL2.IsSmoothContinuous (πσ σ) l) {ψ : ℝ → ℂ} {θ : ℝ} (hψ : HasDerivAt ψ (I * θ) 0)
  (hW : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
include hl hψ hW
end Whittaker
end GroundTheory.Automorphic.ArchWhittaker


