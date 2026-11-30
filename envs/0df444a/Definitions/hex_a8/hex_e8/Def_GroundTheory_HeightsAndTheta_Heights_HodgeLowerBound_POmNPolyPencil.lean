-- Prove2me | Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:13:19.488367+00:00
-- url     : https://prove2.me/theorems/a8e81d1b-79be-4e42-bc2a-ced487a04356
-- title:
--   POm NPoly Pencil
-- statement:
--   Definitions and structural lemmas for POm NPoly Pencil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
namespace PtsPencil
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def IsC2AlongSheets {e : ℕ} (Q : Ideal (MRing ι)) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (f : ((Σ k, ι k) → ℂ) → ℝ) : Prop :=
  ∀ y w γ, IsSheet Q Ψ y w γ → ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ 2 (fun y'' => f (γ y'')) y'
def mixW {e : ℕ} (α β : ((Σ k, ι k) → ℂ) → ℝ) (i : ℕ) : Fin e → ((Σ k, ι k) → ℂ) → ℝ :=
  fun k => if (k : ℕ) < i then β else α
end PtsPencil
end GroundTheory.Heights₂.Heights.LowerBoundFree


