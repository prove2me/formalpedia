-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_spread_pos_c155d3c7944a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:33.320239+00:00
-- url     : https://prove2.me/submissions/5cea099b-65cb-4f9d-9951-bf154260609d

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_99.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsHomDecomp
import Definitions.hex_78.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_RecordEigenInputs
import Definitions.hex_09.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_LineFIsHomogeneous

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution {d : IndexData} {u : Weight d} (hu : IsRegular d u) (τ : Fin d.f) :
    0 < spread d u τ := by
  have h2 := d.two_le_N
  let a : Fin d.N := ⟨0, by omega⟩
  let b : Fin d.N := ⟨1, by omega⟩
  have hab : 0 < u (τ, a) - u (τ, b) := hu τ a b rfl
  have h1 : u (τ, a) ≤ univ.sup' (finN_nonempty d) (fun i => u (τ, i)) :=
    le_sup' (fun i => u (τ, i)) (mem_univ a)
  have h3 : univ.inf' (finN_nonempty d) (fun i => u (τ, i)) ≤ u (τ, b) :=
    inf'_le (fun i => u (τ, i)) (mem_univ b)
  unfold spread
  linarith
end GroundTheory.Heights₂.Heights.TheoremB
