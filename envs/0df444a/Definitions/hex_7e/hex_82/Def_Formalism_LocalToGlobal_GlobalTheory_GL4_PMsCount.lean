-- Prove2me | Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:45:36.423722+00:00
-- url     : https://prove2.me/theorems/7e821d72-ee7c-5f56-a5be-e70d1f6e1f4b
-- title:
--   PMs Count
-- statement:
--   Definitions and structural lemmas for PMs Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsCount.lean

import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
section Count
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def msLat (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (2 * D.R.f * Real.log (C₀ * (C₀ * D.R.f * (n : ℝ) ^ 2 * D.host.v ^ 2 * (Tu D u : ℝ) ^ 2))) +
    4 * D.R.f * n * ((n : ℝ) + 1) * (Real.log (C₀ * D.R.f * (n : ℝ) ^ 2 * D.host.v ^ 2 * (Tu D u : ℝ) ^ 2) / 2)
def IsoCount (D : D7) (C₀ : ℝ) : Prop :=
  ∀ u : D.what₂.Word,
    (∀ i ≤ D.R.m, ∀ (ι : Type) [Fintype ι] (L : ι → Submodule (𝓞 D.host.E) (D.sp.X i).V),
      (∀ c, Submodule.IsLattice D.host.E (L c) ∧ LatT (D.sp.X i) (Tu D u ^ (2 * D.R.f)) (L c)) →
      ∃ R : Finset ι, (∀ c, ∃ r ∈ R, IsoLat (D.sp.X i) (L c) (L r)) ∧
        Real.log R.card ≤ msLat D u C₀ (D.R.N i)) ∧
    ∀ (ι : Type) [Fintype ι] (L : ι → Submodule (𝓞 D.host.E) D.sp.X'.V),
      (∀ c, Submodule.IsLattice D.host.E (L c) ∧ LatT D.sp.X' 1 (L c)) →
      ∃ R : Finset ι, (∀ c, ∃ r ∈ R, IsoLat D.sp.X' (L c) (L r)) ∧
        Real.log R.card ≤ msLat D u C₀ (D.R.N D.R.m - 1)
def DualIdx (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (M : ℕ), 0 < M →
    (∀ i ≤ D.R.m, ∀ L : Submodule (𝓞 D.host.E) (D.sp.X i).V, Submodule.IsLattice D.host.E L →
      LatT (D.sp.X i) (Tu D u ^ (2 * D.R.f)) L →
      (mulDual (D.sp.X i) M L).relIndex (dualSub (D.sp.X i) L) = M ^ (2 * D.R.f * D.R.N i)) ∧
    ∀ L : Submodule (𝓞 D.host.E) D.sp.X'.V, Submodule.IsLattice D.host.E L → LatT D.sp.X' 1 L →
      (mulDual D.sp.X' M L).relIndex (dualSub D.sp.X' L) = M ^ (2 * D.R.f * (D.R.N D.R.m - 1))
end Count
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


