-- Prove2me | Definitions.hex_bd.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelGamA
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelGamA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:24:34.273792+00:00
-- url     : https://prove2.me/theorems/bdf8e9c0-913c-45ec-be4b-3e6595cfa1c1
-- title:
--   Model Gam A
-- statement:
--   Definitions and structural lemmas for Model Gam A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean

import Mathlib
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
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
open Matrix
variable {r : ℕ}
def Eij (i j : Fin r) (s : ℂ) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a b => if a = i ∧ b = j then s else 0
end ReciprocityTheory.ChartRestriction.G.PullbackSections.MG


