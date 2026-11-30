-- Prove2me | Definitions.hex_c0.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SumFlatMapMap
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SumFlatMapMap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T14:29:40.666769+00:00
-- url     : https://prove2.me/theorems/c0984a3e-fb3a-59d7-8eca-9572db392959
-- title:
--   Sum Flat Map Map
-- statement:
--   Definitions and structural lemmas for Sum Flat Map Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/SumFlatMapMap.lean

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_dd.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDS
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Finset
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def lt (ε : Fin n → Bool) (p : Fin n × Fin n) (b : Bool) : Matrix (Fin n) (Fin n) ℂ :=
  if b then S7.cpart2 ε (Matrix.single p.1 p.2 1) else S7.cpart1 ε (Matrix.single p.1 p.2 1)
def wordOf (ε : Fin n → Bool) (w : List (Fin n × Fin n)) (s : Fin w.length → Bool) : List (Matrix (Fin n) (Fin n) ℂ) :=
  List.ofFn fun i => lt ε (w.get i) (s i)
def coefOf (w : List (Fin n × Fin n)) (s : Fin w.length → Bool) : ℂ :=
  ∏ i, if s i then Complex.I else 1
end ReciprocityTheory.ChartRestriction.DS.DecInf


