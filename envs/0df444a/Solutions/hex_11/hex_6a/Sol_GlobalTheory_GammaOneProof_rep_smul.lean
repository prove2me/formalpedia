-- Prove2me | solution 1 for GlobalTheory.GammaOneProof.rep_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T16:08:50.796802+00:00
-- url     : https://prove2.me/submissions/374a1814-ac2b-40ef-ae62-00614e9b1aa5

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_25.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HermitianLatticeIsOpenIsCompactTestStatement
import Definitions.hex_9e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KerLEqTraceDotProductOfIsIsomStatement
import Definitions.hex_2c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PsiKMulNLEqOneOnIntegralLatticeStatement
import Definitions.hex_7b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierIndicatorHermitianIntegralLatticeStatement
import Definitions.hex_87.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilConstantStandardHermitianEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.GammaOneProof
namespace GlobalTheory.GammaOneProof
theorem _root_.solution {G X : Type} [Group G] [TopologicalSpace X] {W : G → (X → ℂ) → X → ℂ} (hW : IsTestRep W)
    (g : G) (c : ℂ) {f : X → ℂ} (hf : IsTest f) : W g (c • f) = c • W g f := by
  have h0 : IsTest (0 : X → ℂ) := ⟨IsLocallyConstant.const (0 : ℂ), HasCompactSupport.zero⟩
  have hz : W g 0 = 0 := by
    have := hW.2.2.2 g 1 0 0 h0 h0
    simpa using this
  have := hW.2.2.2 g c f 0 hf h0
  simpa [hz] using this
end GlobalTheory.GammaOneProof
