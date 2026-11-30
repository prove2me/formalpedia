-- Prove2me | Definitions.hex_cb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockGraphFibreRatio
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockGraphFibreRatio
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:09:05.664759+00:00
-- url     : https://prove2.me/theorems/cb400980-e803-5e49-9e0a-7011b15953de
-- title:
--   PBlock Graph Fibre Ratio
-- statement:
--   Definitions and structural lemmas for PBlock Graph Fibre Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphFibreRatio.lean

import Mathlib
import Definitions.hex_52.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphFibreRatio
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
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
namespace BlockGraphFibreRatio
set_option linter.unusedSectionVars false
section Cone
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end Cone
section Graph
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
end Graph
section Block
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {κ : Type} [Fintype κ]
def nForm (k₀ : K) (N : Matrix (ι k₀) (Ix κ) ℤ) (l : ι k₀) : MRing (Sum.elim ι (GlobalTheory κ)) :=
  ∑ q : Ix κ, C (N l q) * X (inrV q)
end Block
end BlockGraphFibreRatio
end GroundTheory.Heights₂.Heights.HilbertSamuel
end


