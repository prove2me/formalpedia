-- Prove2me | solution 1 for GlobalTheory.GraphTr.X_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:49.490557+00:00
-- url     : https://prove2.me/submissions/afeff1aa-6dcd-4dd2-96ae-cc67edf027ed

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_49.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalThetaGraphRationalIsometryMovedLattice
import Theorems.hex_b2.hex_ed.Thm_GlobalTheory_GraphTr_range_castSucc
import Theorems.hex_51.hex_5b.Thm_GlobalTheory_GraphTr_span_units
import Theorems.hex_e0.hex_6c.Thm_GlobalTheory_GraphTr_frFac_isUnit
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_GraphTr_span_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GraphTr
variable {D : D7}
namespace GlobalTheory.GraphTr
theorem _root_.solution (Z : LocDat D) (p : PlF D) (f : Fin (D.R.rS + 1) → (VS D).V) :
    (locH Z p).X (scaled Z p f) = Submodule.span (D.s.atP p).Ep
      (baseChange₂ D p '' (Submodule.span D.host.E (f '' {i | (i : ℕ) < D.R.rS}) : Set (VS D).V)) := by
  rw [span_bc, Set.image_image]
  unfold Formalism.MainNotions.S.Loc.HermSp.X
  rw [range_castSucc]
  exact span_units (fun a => frFac Z.δ p a) (frFac_isUnit Z p) (fun a => baseChange₂ D p (f a)) _
end GlobalTheory.GraphTr
