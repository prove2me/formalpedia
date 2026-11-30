-- Prove2me | Definitions.hex_0c.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:40:36.006322+00:00
-- url     : https://prove2.me/theorems/0ce9294f-31ef-4c52-8ce1-eaa204062200
-- title:
--   LWMaj A
-- statement:
--   Definitions and structural lemmas for LWMaj A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Rg.Rsw.L.LWMaj
open Metric
section Dyadic
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
def sc (j : ℕ) : Z →L[ℝ] Z := ((2 : ℝ) ^ j)⁻¹ • ContinuousLinearMap.id ℝ Z
def dy (ρ : ContDiffBump (0 : Z)) (j : ℕ) : Z → ℝ := fun z => ρ (sc j z)
end Dyadic
section Coef
variable {Z : Type} [NormedAddCommGroup Z]
def env (S : Set (Z → ℂ)) (j : ℕ) : Set ℝ :=
  insert 0 {r | ∃ u ∈ S, ∃ z : Z, (j = 0 ∨ (2 : ℝ) ^ j ≤ 2 * ‖z‖) ∧ r = ‖u z‖}
def cf (S : Set (Z → ℂ)) (j : ℕ) : ℝ := sSup (env S j)
variable {S : Set (Z → ℂ)} {B : ℕ → ℝ}
end Coef
end PositivityTheory.Rg.Rsw.L.LWMaj
end


