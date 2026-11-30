-- Prove2me | Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:53:52.854128+00:00
-- url     : https://prove2.me/theorems/6d5033a3-6149-5023-9ef6-c5f4f51bc672
-- title:
--   PPower Block Veronese
-- statement:
--   Definitions and structural lemmas for PPower Block Veronese, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace PowerBlockVeronese
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K]
def fam {Ω : Type} [Field Ω] {q r : ℕ} (w : Fin q → Ω) (d : Fin r → ℕ) (e : Fin r → Ω)
    (m : ℕ) : (Fin m → Fin q) ⊕ (Fin r × (Fin q → Fin (m + 1))) → Ω :=
  Sum.elim (fun σ => ∏ l, w (σ l))
    (fun p => if d p.1 + ∑ j, (p.2 j : ℕ) = m then e p.1 * ∏ j, w j ^ (p.2 j : ℕ) else 0)
end PowerBlockVeronese
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


