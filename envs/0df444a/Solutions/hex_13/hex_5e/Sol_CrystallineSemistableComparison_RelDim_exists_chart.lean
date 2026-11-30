-- Prove2me | solution 1 for CrystallineSemistableComparison.RelDim.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:54:13.308108+00:00
-- url     : https://prove2.me/submissions/b4e7ab51-47d4-4d40-9ff0-ba22030957c0

import Mathlib
import Definitions.hex_3f.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_RelDim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open CrystallineSemistableComparison
open CrystallineSemistableComparison.RelDim
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
namespace CrystallineSemistableComparison.RelDim
theorem _root_.solution [Smooth f] (x : X) : ∃ n, Chart f n x := by
  obtain ⟨U, hU, V, hV, hx, e, h⟩ := Smooth.exists_isStandardSmooth f x
  let := (f.appLE U V e).hom.toAlgebra
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h.out
  exact ⟨P.dimension, U, hU, V, hV, hx, e, P.isStandardSmoothOfRelativeDimension rfl⟩
end CrystallineSemistableComparison.RelDim
