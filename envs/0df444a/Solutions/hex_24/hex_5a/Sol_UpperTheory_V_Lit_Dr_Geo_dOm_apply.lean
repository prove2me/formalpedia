-- Prove2me | solution 1 for UpperTheory.V.Lit.Dr.Geo.dOm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:35:22.402406+00:00
-- url     : https://prove2.me/submissions/e51c8456-633f-4956-9b11-a96cf68fe81f

import Mathlib
import Definitions.hex_e5.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DifferentiableAtOm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
open UpperTheory.V.Lit.Dr.Geo
variable {Γ V S : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} (G : Geo Γ V S d)
namespace UpperTheory.V.Lit.Dr.Geo
theorem _root_.solution {q : ℕ} (w : G.Om q) (s : S) {p : V} (hp : p ∈ G.Y) : (G.dOm q w).1 s p = extDeriv (w.1 s) p :=
  Set.indicator_of_mem hp _
end UpperTheory.V.Lit.Dr.Geo
