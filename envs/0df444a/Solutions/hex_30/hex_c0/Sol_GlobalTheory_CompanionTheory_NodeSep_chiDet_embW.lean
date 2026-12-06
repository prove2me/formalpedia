-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NodeSep.chiDet_embW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:28:20.21975+00:00
-- url     : https://prove2.me/submissions/1b469e48-d13b-486c-b923-9bb2684a143c

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_f0.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatTw
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_4c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRangeOfKer
import Definitions.hex_ab.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmVecTranslate
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_1a.hex_3b.Thm_GlobalTheory_CuspRep_det_finGL
import Theorems.hex_a9.hex_6c.Thm_GlobalTheory_CuspRep_finId_det_locGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open GlobalTheory.CompanionTheory.NodeSep PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NodeSep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace GlobalTheory.CompanionTheory.NodeSep
theorem _root_.solution (χ : HChar E) {a : ℕ} (w : HeightOneSpectrum (𝓞 E)) (g : GLw a w) :
    chiDet a χ (embW a w g) = χ.loc w (GeneralLinearGroup.det g) := by
  change (χ : _ →* ℂˣ) (GeneralLinearGroup.det (finGL E a (locGL E a w g))) = _
  rw [det_finGL, finId_det_locGL]
  rfl
end GlobalTheory.CompanionTheory.NodeSep
