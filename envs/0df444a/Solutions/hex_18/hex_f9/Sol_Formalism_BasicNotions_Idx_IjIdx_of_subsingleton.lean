-- Prove2me | solution 1 for Formalism.BasicNotions.Idx.IjIdx_of_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:39:02.069906+00:00
-- url     : https://prove2.me/submissions/0d0226d7-dcff-4916-877a-54c192787077

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Idx
open NumberField IsDedekindDomain Formalism.BasicNotions
namespace Formalism.BasicNotions.Idx
theorem _root_.solution {D : D7} (X : DivX D) (μ : D.what₂.Tup) (j : ℕ) (w : D.what₂.places.Pl)
    [Subsingleton (X.MjH j).V] : IjIdx X μ j w = 0 := by
  have h : (X.MjH j).L = thTj X μ j := SetLike.ext fun x => by
    rw [Subsingleton.elim x 0]; exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
  unfold IjIdx Formalism.HermitianLatticesTheory.lidx
  rw [h]; exact sub_self _
end Formalism.BasicNotions.Idx
