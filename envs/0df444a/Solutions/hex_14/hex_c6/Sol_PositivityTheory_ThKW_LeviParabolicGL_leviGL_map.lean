-- Prove2me | solution 1 for PositivityTheory.ThKW.LeviParabolicGL.leviGL_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:52:41.664478+00:00
-- url     : https://prove2.me/submissions/c8b1c93d-5457-4b81-b44b-91ecdd98b99d

import Mathlib
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_24.hex_66.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_CAFInvol
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_94.hex_52.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LeviGLInvVal
import Theorems.hex_ff.hex_29.Thm_PositivityTheory_ThKW_LeviParabolicGL_L_map
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LeviParabolicGL
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ℕ}
namespace PositivityTheory.ThKW.LeviParabolicGL
theorem _root_.solution {R' : Type} [CommRing R'] (φ : R →+* R') (c : R →+* R) (c' : R' →+* R')
    (hφ : ∀ x, φ (c x) = c' (φ x)) {r : R} (hr : 2 * r = 1) (hr' : 2 * φ r = 1)
    {J : Matrix (Fin n) (Fin n) R} (hJu : IsUnit J.det) (hJu' : IsUnit (J.map φ).det) (t : GL (Fin n) R) :
    Formalism.UG.bc φ (leviGL c hr hJu t) = leviGL c' hr' hJu' (Matrix.GeneralLinearGroup.map φ t) := by
  ext1
  show ((L c r J t.1 (t⁻¹).1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).map φ =
    (L c' (φ r) (J.map φ) (t.1.map φ) ((t⁻¹).1.map φ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  rw [← Matrix.submatrix_map, L_map φ c c' hφ r hJu]
end PositivityTheory.ThKW.LeviParabolicGL
