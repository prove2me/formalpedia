-- Prove2me | solution 1 for GlobalTheory.Unfold.LsubG.mem_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:30:06.947277+00:00
-- url     : https://prove2.me/submissions/fcd1de8c-9e26-4dee-bb70-e870b889ac5e

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerPreimageEqOfLocalInnerLatticeEq
import Theorems.hex_7c.hex_6e.Thm_GlobalTheory_T_numberField_lattice_determined_by_local_lattices
import Theorems.hex_19.hex_b6.Thm_GlobalTheory_Unfold_LatLoc_baseChange_eq
import Theorems.hex_55.hex_18.Thm_GlobalTheory_Unfold_LatLoc_isLattice_map
import Theorems.hex_b1.hex_62.Thm_GlobalTheory_Unfold_LatLoc_localLattice_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.LsubG
variable {D : D7}
namespace GlobalTheory.Unfold.LsubG
theorem _root_.solution (Z : LocDat D) (Γ : LV D) (hΓ : Submodule.IsLattice D.host.E Γ) (x : (VS D).V)
    (h : ∀ p, baseChange₂ D p x ∈ lattice₂ D Z.M p Γ) : x ∈ Γ := by
  have r := ((GlobalTheory.T.numberField_lattice_determined_by_local_lattices (GlobalTheory.HL.placesOf Z) (nV D) (LatLoc.cL Γ) (LatLoc.isLattice_map _ _ hΓ)).1
    (LatLoc.cE D x)).2 (fun p => by rw [← LatLoc.baseChange_eq, ← LatLoc.localLattice_eq]; exact h p)
  obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.1 r
  have : y = x := (LatLoc.cE D).injective hxy
  exact this ▸ hy
end GlobalTheory.Unfold.LsubG
