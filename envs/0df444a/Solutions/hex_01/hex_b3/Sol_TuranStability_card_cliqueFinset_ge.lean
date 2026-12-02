-- Prove2me | solution 1 for TuranStability.card_cliqueFinset_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:08:49.901543+00:00
-- url     : https://prove2.me/submissions/1ebce5cd-4696-4c06-8f83-b64c41d99b34

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_ee.hex_fb.Thm_TuranStability_CliqueCounting_card_cliqueFinset_ge


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
namespace TuranStability
theorem _root_.solution [Fintype α] [DecidableEq α] {r : ℕ} (s : Fin r → Finset α)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hεd : 2 * r * ε ≤ d ^ (r - 1))
    (hdisj : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    d ^ r.choose 2 / 2 ^ r * ∏ i, (#(s i) : ℝ) ≤ #(G.cliqueFinset r) :=
  _root_.CliqueCounting.card_cliqueFinset_ge G s hε hd hεd hdisj hu hdens
end TuranStability
