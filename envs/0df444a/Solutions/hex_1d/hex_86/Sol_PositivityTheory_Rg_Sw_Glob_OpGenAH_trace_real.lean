-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.OpGenAH.trace_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:29:31.876193+00:00
-- url     : https://prove2.me/submissions/c052b9d1-60c9-4b17-a7e0-dd025c9cc8c6

import Definitions.hex_e3.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenSt
import Definitions.hex_c1.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenA
import Theorems.hex_a6.hex_82.Thm_PositivityTheory_Rg_Sw_Glob_OpGenAH_gramX_herm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ContDiff
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.OpGenAH
variable {m n : ℕ}
local notation "EE" => (Fin m → Fin n → ℂ)
namespace PositivityTheory.Rg.Sw.Glob.OpGenAH
theorem _root_.solution (ε : Fin m → Bool) (b : Matrix (Fin n) (Fin n) ℂ) (hb : bᴴ = b) (u : EE) :
    (((b * gramX ε u).trace.re : ℝ) : ℂ) = (b * gramX ε u).trace := by
  have h : star (b * gramX ε u).trace = (b * gramX ε u).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, gramX_herm, hb, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.1 h
end PositivityTheory.Rg.Sw.Glob.OpGenAH
