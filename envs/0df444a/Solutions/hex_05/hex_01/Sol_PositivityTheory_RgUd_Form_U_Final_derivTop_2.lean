-- Prove2me | solution 2 for PositivityTheory.RgUd.Form.U.Final.derivTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:01:37.508771+00:00
-- url     : https://prove2.me/submissions/f1a7b4a9-5c0c-46d4-984f-e13a9e2be632

import Definitions.hex_b8.hex_93.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_NabsDetScalar
import Definitions.hex_38.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryDensity_UDens
import Definitions.hex_6e.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_PsdLeftZero
import Definitions.hex_7f.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SubquotientEigenvectors_ExistsEigenOfSubquot
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Definitions.hex_cb.hex_93.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_ULift
import Definitions.hex_98.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerivPos
import Theorems.hex_e8.hex_cb.Thm_PositivityTheory_RgUd_Form_U_Asm_uAsm
import Theorems.hex_a4.hex_3e.Thm_PositivityTheory_RgUd_Form_U_Atom_uAtom
import Theorems.hex_88.hex_c8.Thm_PositivityTheory_RgUd_Form_U_Atom_uSplit
import Theorems.hex_73.hex_15.Thm_PositivityTheory_RgUd_Form_U_Dens_uDens
import Theorems.hex_24.hex_f7.Thm_PositivityTheory_RgUd_Form_U_Eig_uAdm
import Theorems.hex_e2.hex_e3.Thm_PositivityTheory_RgUd_Form_U_Eig_uEig
import Theorems.hex_82.hex_b6.Thm_PositivityTheory_RgUd_Form_U_Lift2_uLift
import Theorems.hex_65.hex_8c.Thm_PositivityTheory_RgUd_Form_U_Shell_uShell


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Final
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Final
theorem _root_.solution : PositivityTheory.RgUd.ThmB k → PositivityTheory.RgUd.DerivTop k := fun hB =>
  (Asm.uAsm (k := k) (Atom.uAtom (k := k)) (Dens.uDens k) (Atom.uSplit (k := k)) (Lift2.uLift (k := k)) (Shell.uShell (k := k)) (Eig.uEig k) (Eig.uAdm k) hB).1
end PositivityTheory.RgUd.Form.U.Final
