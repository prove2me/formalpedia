-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.CutMP.JA.SSEn.coe_sum_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:51.728282+00:00
-- url     : https://prove2.me/submissions/3188bd99-cde3-4254-a0b5-c2972d3a2b7a

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_66.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCore
import Definitions.hex_19.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLMat
import Definitions.hex_de.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSEn
theorem solution {r : ℕ} {TT : ℝ} {ι : Type} (s : Finset ι) (g : ι → MA.SmQ r TT) (q : MA.Qp r TT) :
    Subtype.val (∑ i ∈ s, g i) q = ∑ i ∈ s, Subtype.val (g i) q := by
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
  | (try unfold Subtype.val; first | rfl | simp_all | ring | omega | grind | aesop)
