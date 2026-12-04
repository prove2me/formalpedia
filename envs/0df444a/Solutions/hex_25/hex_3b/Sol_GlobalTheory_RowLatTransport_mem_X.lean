-- Prove2me | solution 1 for GlobalTheory.RowLatTransport.mem_X
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T20:23:49.024174+00:00
-- url     : https://prove2.me/submissions/d77d96ba-f27a-46d5-8667-730b72c84c58

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
import Definitions.hex_37.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalUnimodularHolds
import Definitions.hex_4a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticePropertiesTransportByIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowLatTransport
variable {D : D7}
variable {T : D.host.E} {F0 G' : FlagG (VS D) D.R.rS T} {g : GV D}
theorem solution (hfr : ∀ a, g (F0.fvec a) = G'.fvec a) (v : (VS D).V) : v ∈ F0.X ↔ g v ∈ G'.X := by
  have he : ∀ i, g (F0.e i) = G'.e i := by
    intro i
    have := hfr i.castSucc
    simpa [FlagG.fvec] using this
  have hmap : F0.X.map (g : (VS D).V →ₗ[D.host.E] (VS D).V) = G'.X := by
    rw [FlagG.X, FlagG.X, Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span _) (congrArg Set.range (funext he))
  rw [← hmap]
  constructor
  · intro h
    exact Submodule.mem_map_of_mem h
  · intro h
    obtain ⟨w, hw, hgw⟩ := h
    rwa [← g.injective hgw]
