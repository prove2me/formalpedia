-- Prove2me | solution 1 for GlobalTheory.ConjDeriv.fderiv_conj_conj_coordVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:47:47.952821+00:00
-- url     : https://prove2.me/submissions/656a8200-db8a-411c-a082-ecffadcf9d14

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateChartDerivative
import Theorems.hex_6d.hex_83.Thm_GlobalTheory_ConjDeriv_conjCoord_apply
import Theorems.hex_8c.hex_3c.Thm_GlobalTheory_ConjDeriv_conjCoord_coordVec
import Theorems.hex_0c.hex_8b.Thm_GlobalTheory_ConjDeriv_hasFDerivAt_conj_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexConjugate
namespace GlobalTheory.ConjDeriv
theorem _root_.solution : ∀ (n m : ℕ) (G G' : V n → V m) (v : V n), DifferentiableAt ℂ G (GlobalTheory.ConjChart.conjCoord n v) → (G' =ᶠ[𝓝 v] fun w => GlobalTheory.ConjChart.conjCoord m (G (GlobalTheory.ConjChart.conjCoord n w))) → ∀ (b : Fin n) (a : Fin m), fderiv ℂ G' v (GlobalTheory.GoodMetric.coordVec b) a = conj (fderiv ℂ G (GlobalTheory.ConjChart.conjCoord n v) (GlobalTheory.GoodMetric.coordVec b) a) := by
  intro n m G G' v hG hG' b a
  obtain ⟨L', hL', hv⟩ := GlobalTheory.ConjDeriv.hasFDerivAt_conj_conj hG
  rw [hG'.fderiv_eq, hL'.fderiv, hv, GlobalTheory.ConjDeriv.conjCoord_coordVec, GlobalTheory.ConjDeriv.conjCoord_apply]
end GlobalTheory.ConjDeriv
