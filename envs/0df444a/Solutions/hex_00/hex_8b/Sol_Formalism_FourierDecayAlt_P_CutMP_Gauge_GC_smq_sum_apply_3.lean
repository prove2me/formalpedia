-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.smq_sum_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:34.478949+00:00
-- url     : https://prove2.me/submissions/f1da2acc-369d-468b-972a-6f837853fb86

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
theorem solution {r : ℕ} {TT : ℝ} {ι : Type} (s : Finset ι) (F : ι → MA.SmQ r TT) (q : MA.Qp r TT) :
    ((∑ i ∈ s, F i : MA.SmQ r TT) : MA.Qp r TT → ℂ) q = ∑ i ∈ s, (F i : MA.Qp r TT → ℂ) q := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold MA.Qp; first | rfl | simp_all | ring | omega | grind | aesop)
