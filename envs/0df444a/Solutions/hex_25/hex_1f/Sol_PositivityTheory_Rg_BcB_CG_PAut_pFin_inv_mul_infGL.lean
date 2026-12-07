-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PAut.pFin_inv_mul_infGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:49:29.617195+00:00
-- url     : https://prove2.me/submissions/0114747c-3451-4dda-b3ed-944b6536286e

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_65.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenformsStatement
import Definitions.hex_d3.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjugateRationalEntriesBounded
import Definitions.hex_71.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PFinInvMulInfGL
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH TypeH)
open PositivityTheory.RgBcC.Bridge (along BridgeSt)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.PAut
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Rg.BcB.CG.PAut
theorem _root_.solution (g : GA E a) (y : GL (Fin a) (Cinf E)) (i j : Fin a) :
    pFin E (((g * infGL E a y)⁻¹).val i j) = pFin E ((g⁻¹).val i j) := by
  have e : GeneralLinearGroup.map (pFin E) (g * infGL E a y)⁻¹ = GeneralLinearGroup.map (pFin E) g⁻¹ := by
    rw [map_inv, map_mul, pFin_infGL, mul_one, ← map_inv]
  exact congrArg (fun h : GL (Fin a) (Af E) => h.val i j) e
end PositivityTheory.Rg.BcB.CG.PAut
