-- Prove2me | solution 1 for GroundTheory.Global.idealFiniteAdeles_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:20:59.155811+00:00
-- url     : https://prove2.me/submissions/4dce2f75-24c4-4f3f-bbea-a3725e16763f

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup WithZero
namespace GroundTheory.Global
theorem _root_.solution {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (h : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J) :
    (idealFiniteAdeles I : Set (FiniteAdeleRing (𝓞 K) K)) ⊆ idealFiniteAdeles J := by
  intro x hx v
  refine (hx v).trans ?_
  exact exp_le_exp.2 (neg_le_neg (FractionalIdeal.count_mono K v I.ne_zero h))
end GroundTheory.Global
