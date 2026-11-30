-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.lc_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:23:53.745889+00:00
-- url     : https://prove2.me/submissions/71b53257-2d3b-4fe6-b49d-34d6d1e1526e

import Definitions.hex_8c.hex_0d.Def_Formalism_WachLatticeTwists_DenseTopActions_Statement
import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
variable {A : Type} [CommRing A] {ι : Type} {D : Type} [AddCommGroup D] [Module A D]
  {As : Type} [CommRing As]
namespace Formalism.RepresentationBoundsCohomology.JW
theorem _root_.solution (jS : As →+* (ι → A)) {r : ℕ} (b : Fin r → ι → D) (k : Fin r) (a : As) :
    lc jS b (Pi.single k a) = jS a • b k := by
  classical
  rw [lc, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp
end Formalism.RepresentationBoundsCohomology.JW
