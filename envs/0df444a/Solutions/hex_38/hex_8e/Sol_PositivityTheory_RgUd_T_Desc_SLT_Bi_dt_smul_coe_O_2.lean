-- Prove2me | solution 2 for PositivityTheory.RgUd.T.Desc.SLT.Bi.dt_smul_coe_O
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:49:33.921341+00:00
-- url     : https://prove2.me/submissions/ded192f2-1070-4e19-8859-7c589386ddcf

import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
import Definitions.hex_ae.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_MatIdxB
import Definitions.hex_80.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_DtExistsScaleFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
theorem solution (o : 𝒪[k]) (x : Matrix (Fin n) (Fin n) k) : o • x = (o : k) • x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
