-- Prove2me | solution 1 for GlobalTheory.T.movedRowLattice_term_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:33:27.690543+00:00
-- url     : https://prove2.me/submissions/b97dc17d-70c2-4fe1-86a2-18ddba7c4ec4

import Mathlib
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedRowLatticeTermIsLattice
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_bf.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedRowLatticeTermIsLatticeStatement
import Theorems.hex_a5.hex_3e.Thm_GlobalTheory_HL_term_lat_isLattice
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
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) (Z : LocDat D) {T T' : D.host.E} (F0 : LFlag (VS D) D.R.rS T) (F0' : LFlag (VS D) D.R.rS T') (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (G : GFrames (placesOf Z) D.R.rS D.R.k) (c : GCoord Z F0 F0' FP G) (t : TauC Y u u') (ρ : (VS D).V ≃ₗ[D.host.E] (VS D).V), Submodule.IsLattice D.host.E (c.lat ρ t.lam) := by
  first | exact @GlobalTheory.HL.term_lat_isLattice | exact GlobalTheory.HL.term_lat_isLattice | (intros; apply GlobalTheory.HL.term_lat_isLattice <;> assumption)
