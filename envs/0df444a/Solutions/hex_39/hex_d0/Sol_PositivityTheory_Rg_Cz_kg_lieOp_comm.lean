-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.kg_lieOp_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:45:54.063161+00:00
-- url     : https://prove2.me/submissions/e998c659-583b-486c-974b-87751ed2f933

import Definitions.hex_1e.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgCoordAtEmbOfNe
import Definitions.hex_20.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgLieOpComm
import Theorems.hex_4f.hex_9f.Thm_GlobalTheory_CuspRep_lie_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (π : CuspSub E a) (Ξ : AlgRep E a) (σ : ℝ)
namespace PositivityTheory.Rg.Cz
theorem _root_.solution (X Y : Matrix (Fin a) (Fin a) (Cinf E)) :
    lieOp π (toL X) * lieOp π (toL Y) - lieOp π (toL Y) * lieOp π (toL X) = lieOp π (toL (X * Y - Y * X)) := by
  refine LinearMap.ext fun φ => Subtype.ext ?_
  have h := LinearMap.congr_fun (lie_comm (E := E) (a := a) (toL X) (toL Y)) φ.1
  have e : toL (X * Y - Y * X) =
      toL (Matrix.of (toL X) * Matrix.of (toL Y)) - toL (Matrix.of (toL Y) * Matrix.of (toL X)) := rfl
  rw [e, map_sub]
  exact h
end PositivityTheory.Rg.Cz
