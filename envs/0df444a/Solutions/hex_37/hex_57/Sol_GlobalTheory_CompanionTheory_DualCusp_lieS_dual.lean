-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualCusp.lieS_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:41.631068+00:00
-- url     : https://prove2.me/submissions/cf103940-70ae-4fb0-a71b-e90efb77bf90

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_3a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothConjugateInverseMem
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_9c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormConjugateInverse
import Theorems.hex_12.hex_c3.Thm_GlobalTheory_CompanionTheory_DualCusp_act_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open PositivityTheory.PRW.GKD GlobalTheory.SmGL GlobalTheory.ThetaPull
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualCusp
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.DualCusp
theorem _root_.solution (i j : Fin a) (x : Cinf E) (φ : Sm E a) :
    lieS E a i j x (dual E a φ) = -dual E a (lieS E a j i x φ) := by
  have h := act_dual (.lie (toL (Matrix.single i j x))) φ
  have e : (toL (-(Matrix.of (toL (Matrix.single i j x)))ᵀ) : Lie E a) = -toL (Matrix.single j i x) := by
    change toL (-(Matrix.single i j x)ᵀ) = _
    rw [Matrix.transpose_single]
    rfl
  change lie E a _ _ = dual E a (lie E a (toL (-(Matrix.of (toL (Matrix.single i j x)))ᵀ)) φ) at h
  rw [e, map_neg, LinearMap.neg_apply, map_neg] at h
  exact h
end GlobalTheory.CompanionTheory.DualCusp
