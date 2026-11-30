-- Prove2me | solution 1 for GroundTheory.Global.mem_idealFiniteAdeles_iff_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:43:22.144156+00:00
-- url     : https://prove2.me/submissions/99b8507f-a1e5-42dc-877a-776b21302d15

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Theorems.hex_13.hex_16.Thm_GroundTheory_Global_ofFinite_val_snd
import Theorems.hex_1e.hex_fc.Thm_GroundTheory_Global_mem_idealFiniteAdeles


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
theorem _root_.solution (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (b : FiniteAdeleRing (𝓞 K) K) ∈ idealFiniteAdeles L ↔ ∀ v : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K v (L : FractionalIdeal (𝓞 K)⁰ K) ≤ ord v (ofFinite b) := by
  rw [mem_idealFiniteAdeles]
  refine forall_congr' fun v ↦ ?_
  have h := valued_ne_zero v (ofFinite b)
  rw [ofFinite_val_snd] at h
  rw [ord, ofFinite_val_snd, ← log_le_iff_le_exp h]
  omega
end GroundTheory.Global
