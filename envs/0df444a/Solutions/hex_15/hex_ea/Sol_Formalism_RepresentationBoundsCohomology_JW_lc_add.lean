-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.lc_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:49:28.985811+00:00
-- url     : https://prove2.me/submissions/b8087ee9-266f-465f-b529-bc9e935adcbc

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
theorem _root_.solution (jS : As →+* (ι → A)) {r : ℕ} (b : Fin r → ι → D) (c c' : Fin r → As) :
    lc jS b (c + c') = lc jS b c + lc jS b c' := by
  simp [lc, add_smul, Finset.sum_add_distrib]
end Formalism.RepresentationBoundsCohomology.JW
