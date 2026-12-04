-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.GLG.okG_qG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:04:56.489479+00:00
-- url     : https://prove2.me/submissions/a5b1a826-bd5b-4a99-b693-a30868ee19d3

import Definitions.hex_86.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLow
import Definitions.hex_c3.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateLowerBound
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_11.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGInt
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_91.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowGermW
import Definitions.hex_f4.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowGerm
import Theorems.hex_e0.hex_3b.Thm_Formalism_FourierDecayAlt_P_CutBP_GLG_mem_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
open Formalism.FourierDecayAlt.P.CutBP.GLG
namespace Formalism.FourierDecayAlt.P.CutBP.GLG
theorem _root_.solution (m : ℕ) (K : Set ℂ) (x Dv : ℂ) (hx : x ≠ 0) (hD : Dv ∈ K) (j : Option ℂ)
    (hj : j ∈ Finset.insertNone (G.rootSet (m + 2) ((-1) ^ (m + 3) * Dv))) : FormNormSumIdentities.okG m K (qG m x Dv j) := by
  cases j with
  | none =>
    refine ⟨inv_ne_zero hx, ?_⟩
    have e : x ^ (m + 1) * Dv * x⁻¹ ^ (m + 1) = Dv := by rw [inv_pow]; field_simp
    show x ^ (m + 1) * Dv * x⁻¹ ^ (m + 1) ∈ K
    rw [e]; exact hD
  | some z =>
    have hj' : z ∈ G.rootSet (m + 2) ((-1) ^ (m + 3) * Dv) := Finset.mem_insertNone.1 hj z rfl
    exact ⟨Dv, hD, mem_root.1 hj'⟩
end Formalism.FourierDecayAlt.P.CutBP.GLG
