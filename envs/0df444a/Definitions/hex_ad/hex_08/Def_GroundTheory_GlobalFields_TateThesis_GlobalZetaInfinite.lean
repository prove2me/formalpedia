-- Prove2me | Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
-- name    : GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:59:34.592064+00:00
-- url     : https://prove2.me/theorems/ad08028d-9725-5b0f-b843-d09756751f38
-- title:
--   Global Zeta Infinite
-- statement:
--   Definitions and structural lemmas for Global Zeta Infinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaInfinite.lean

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
namespace GroundTheory.Global
noncomputable section
open InfinitePlace InfinitePlace.Completion
section Completion
variable {K : Type*} [Field K]
def placeZetaBound (w : InfinitePlace K) (σ : ℝ) (k : ℕ) (z : (w.Completion)ˣ) : ℝ :=
  ‖(z : w.Completion)‖ ^ ((w.mult : ℝ) * σ) / (1 + ‖(z : w.Completion)‖) ^ k
end Completion
variable {K : Type*} [Field K] [NumberField K]
def infiniteZetaBound (σ : ℝ) (k : ℕ) (a : (InfiniteAdeleRing K)ˣ) : ℝ :=
  ∏ w : InfinitePlace K, ‖(a : InfiniteAdeleRing K) w‖ ^ ((w.mult : ℝ) * σ) /
    (1 + ‖(a : InfiniteAdeleRing K) w‖) ^ k
end
end GroundTheory.Global


