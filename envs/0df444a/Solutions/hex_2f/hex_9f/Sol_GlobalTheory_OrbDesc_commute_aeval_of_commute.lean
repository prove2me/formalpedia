-- Prove2me | solution 1 for GlobalTheory.OrbDesc.commute_aeval_of_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:28:08.256213+00:00
-- url     : https://prove2.me/submissions/bc49893d-e736-46e2-ba95-fa28dd6b6674

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_36.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerBasisOfCharpolySeparable
import Definitions.hex_7c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjCentralizerLeBlockDiagonalLevi
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.OrbDesc
namespace GlobalTheory.OrbDesc
theorem _root_.solution {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {F f : Module.End K V} (h : Commute F f) (p : K[X]) : Commute F (aeval f p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n c =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_right c F).mul_right (h.pow_right n)
end GlobalTheory.OrbDesc
