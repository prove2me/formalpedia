-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.act_num_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:22:51.403808+00:00
-- url     : https://prove2.me/submissions/a95a3c07-2220-4929-bf42-67b8859c3b0b

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_01.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpansionSiteZeroInduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)} {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (K : Submodule ℂ (RadSp k r z z' π π')) {N : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))} (hN : IsNum N)
    {v : Ix S → RadSp k r z z' π π'} (hv : ∀ b, v b ∈ K) : ∀ b, act N v b ∈ K := by
  intro b
  unfold act
  refine K.sum_mem fun c _ => ?_
  obtain ⟨q, hq⟩ := hN b c
  rw [hq]
  show (algebraMap ℂ (Module.End ℂ (RadSp k r z z' π π')) q) (v c) ∈ K
  rw [Module.algebraMap_end_apply]
  exact K.smul_mem q (hv c)
end Formalism.FourierDecayAlt.P.CutSE
