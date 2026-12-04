-- Prove2me | solution 1 for GlobalTheory.RowLatTransport.mem_dual
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T09:03:05.555869+00:00
-- url     : https://prove2.me/submissions/5497cd5a-6121-48bb-9d61-689175545f47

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
theorem solution (hg : g ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (Λ : LV D) (x : (VS D).V) :
    x ∈ Formalism.HermitianLatticesTheory.dual (VS D).hT (Formalism.HermitianLatticesTheory.gmap g⁻¹ Λ) ↔ g x ∈ Formalism.HermitianLatticesTheory.dual (VS D).hT Λ := by
  have key : ∀ y, (VS D).hT (g⁻¹ y) x = (VS D).hT y (g x) := by
    intro y
    have := hg (g⁻¹ y) x
    rw [← this]
    have e : g (g⁻¹ y) = y := by
      change g (g.symm y) = y
      simp
    rw [e]
  simp only [Formalism.HermitianLatticesTheory.dual, Formalism.E.hdual,
    Formalism.HermitianLatticesTheory.gmap, Submodule.mem_iInf, Submodule.mem_comap,
    Submodule.mem_map, LinearMap.restrictScalars_apply]
  constructor
  · intro h y hy
    have := h (g⁻¹ y) ⟨y, hy, rfl⟩
    rwa [key] at this
  · rintro h _ ⟨y, hy, rfl⟩
    have := h y hy
    simp only [LinearEquiv.coe_coe]
    rw [key]; exact this
