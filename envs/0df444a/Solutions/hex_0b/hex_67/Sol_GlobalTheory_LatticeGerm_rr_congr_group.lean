-- Prove2me | solution 1 for GlobalTheory.LatticeGerm.rr_congr_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:24:11.051618+00:00
-- url     : https://prove2.me/submissions/050b8bfa-deb9-4e0e-b439-819e9c431faf

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_6d.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateBound
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_2c.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStep
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSumOfCompactCoefficientPositivity
import Theorems.hex_4f.hex_15.Thm_GlobalTheory_LatticeGerm_slv_congr_group
import Theorems.hex_4b.hex_ae.Thm_Formalism_FourierDecayAlt_P_PBG_formLev_congrGV
import Theorems.hex_f6.hex_94.Thm_Formalism_FourierDecayAlt_P_PBL_rr_eq_form
import Theorems.hex_c9.hex_5b.Thm_Formalism_FourierDecayAlt_P_PBL_rr_zero_of_not


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LatticeGerm
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace GlobalTheory.LatticeGerm
theorem _root_.solution (p : KB.Pl P Wp Wq) {F F' : B.Mat P.k P.r → (Wq →L[ℂ] Wp)}
    (hFF : ∀ g ∈ B.GV P.k P.r, F g = F' g) (i : ℕ) (hi : i ≤ P.r) (w : List C.Letter) (a a' : C.LPt) :
    p.RR F i w a a' = p.RR F' i w a a' := by
  by_cases h : D.IsLocPt a i ∧ D.IsLocPt a' i
  · rw [PBL.rr_eq_form p F i hi w a a' h.1 h.2, PBL.rr_eq_form p F' i hi w a a' h.1 h.2]
    exact PBG.formLev_congrGV p.T _ ⟨i, by omega⟩ w _ _ _ _
      (fun e => slv_congr_group p.T hFF i hi w a h.1 e) (fun e => slv_congr_group p.T hFF i hi w a' h.2 e)
  · rw [PBL.rr_zero_of_not p F i w a a' h, PBL.rr_zero_of_not p F' i w a a' h]
end GlobalTheory.LatticeGerm
