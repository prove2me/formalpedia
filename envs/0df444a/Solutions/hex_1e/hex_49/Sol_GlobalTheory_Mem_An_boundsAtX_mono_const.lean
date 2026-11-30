-- Prove2me | solution 1 for GlobalTheory.Mem.An.boundsAtX_mono_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:43:52.567675+00:00
-- url     : https://prove2.me/submissions/b3dab6fa-831f-42f4-b563-83b118e15f2c

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_84.hex_90.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__Jutila_fbdb89691f60b7b2
import Definitions.hex_f1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeThreeModEightGoodStatement
import Definitions.hex_11.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeSevenModSixteenGoodStatement
import Definitions.hex_df.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimePairBoxBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An
namespace GlobalTheory.Mem.An
theorem _root_.solution {x eps C C' : ℝ} {f : ℕ → ℂ} {M : ℕ} (hx : 0 ≤ Real.log x) (hC : C ≤ C')
    (h : BoundsAtX x eps C f M) : BoundsAtX x eps C' f M := by
  intro N _ χ hχ
  obtain ⟨h1, h2⟩ := h N χ hχ
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hC hx)⟩
end GlobalTheory.Mem.An
