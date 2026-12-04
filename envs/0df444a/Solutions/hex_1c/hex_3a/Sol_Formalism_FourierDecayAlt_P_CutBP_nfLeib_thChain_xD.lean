-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.nfLeib_thChain_xD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:20:41.758408+00:00
-- url     : https://prove2.me/submissions/658cfc4d-f739-4a8d-bc97-5e80633f6857

import Definitions.hex_d1.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeib
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_c0.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibAsm
import Theorems.hex_20.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutBP_nfLeib_xD_contDiff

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
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (φ : ℝ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ThChain (fun n => xD^[n] φ) := by
  intro n x hx
  have h := nfLeib_xD_contDiff φ hφ n
  have hd := ((contDiff_infty_iff_deriv.1 h).1 x).hasDerivAt
  have hx0 : x ≠ 0 := hx.ne'
  have e : xD^[n + 1] φ x / x = deriv (xD^[n] φ) x := by
    rw [Function.iterate_succ_apply']
    show x * deriv (xD^[n] φ) x / x = _
    field_simp
  show HasDerivAt (xD^[n] φ) (xD^[n + 1] φ x / x) x
  rw [e]
  exact hd
end Formalism.FourierDecayAlt.P.CutBP
