-- Prove2me | Definitions.hex_2d.hex_e6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_NoncompactGapAtLeastRange
-- name    : Formalism_LocalToGlobal_BesselHermitianTheta_NoncompactGapAtLeastRange
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:47:37.83405+00:00
-- url     : https://prove2.me/theorems/2de6bb8f-c9aa-54e5-b6aa-4756d0a79409
-- title:
--   Noncompact Gap At Least Range
-- statement:
--   Definitions and structural lemmas for Noncompact Gap At Least Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/NoncompactGapAtLeastRange.lean

import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
namespace Formalism.L2.Theta
def NoncompactGapAtLeastRange (p q : ℕ) (lam : Ix p q → ℚ) : Prop := ∃ h : ℝ, GapGe lam h ∧ rangeOfSeventhSum p q ≤ h
def sparBound (n p q : ℕ) : ℝ := max (2 * (n : ℝ)) (8 * (n : ℝ) * ((min p q : ℕ) : ℝ))
def SParGap (n p q : ℕ) (S : SPar) : Prop :=
  p = 0 ∨ q = 0 ∨ ∃ h : ℝ, sparBound n p q < h ∧
    ∀ x ∈ S, ∀ y ∈ S, x.2 ≠ y.2 → h ≤ |((x.1 : ℚ) : ℝ) - ((y.1 : ℚ) : ℝ)|
end Formalism.L2.Theta
end


