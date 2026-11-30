-- Prove2me | Definitions.hex_e4.hex_cb.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_smoothLie
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_smoothLie
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:13:22.474134+00:00
-- url     : https://prove2.me/theorems/e4cbf3bc-a0d6-552b-9f8a-5ca02977c83f
-- title:
--   smooth Lie
-- statement:
--   Definitions and structural lemmas for smooth Lie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/smoothLie.lean

import Mathlib
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_f9.hex_85.Def_GroundTheory_AutomorphicForms_GKModules_RightRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NormedSpace Set Filter Topology
open scoped Manifold ContDiff
namespace Ad3.GA.SmoothLie
open GroundTheory.Automorphic
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
def tailProd {d : ℕ} (X : Fin d → 𝔤) (t : Fin d → ℝ) (i : Fin d) : G :=
  (List.ofFn fun k => if i < k then h.expG (t k • X k) else 1).prod
def coef {d : ℕ} (b : Module.Basis (Fin d) ℝ 𝔤) (t : Fin d → ℝ) (i j : Fin d) : ℝ :=
  b.repr (h.Ad (tailProd h b t i)⁻¹ (b i)) j
structure GoodFam {ι : Type*} (P : (ι → G → ℂ) → Prop) : Prop where
  smooth : ∀ F, P F → ∀ q, h.IsSmoothFun (F q)
  deriv : ∀ F, P F → ∀ X : 𝔤, P fun q => h.rightDeriv X (F q)
  maj : ∀ F, P F → ∀ K : Set G, IsCompact K →
    ∃ u : ι → ℝ, Summable u ∧ ∀ q, ∀ x ∈ K, ‖F q x‖ ≤ u q
variable {h}
end Ad3.GA.SmoothLie


