-- Prove2me | solution 1 for GlobalTheory.T.jacquet_vector_fixed_deep_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:51:31.936125+00:00
-- url     : https://prove2.me/submissions/3c55f062-cafc-4466-af87-82eda4718d59

import Mathlib
import Definitions.hex_4f.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetVectorFixedDeepLevel
import Definitions.hex_08.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_GenericPrincipalSeries_GenericPrincipalSeries
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_74.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetVectorFixedDeepLevelStatement
import Theorems.hex_c6.hex_0f.Thm_GlobalTheory_CompanionTheory_JacSmooth_jac_fixed_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (hd : ∑ _a : Fin n, 1 = n) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → ∀ w : Jacquet π (unipRad k (stdBlocks (fun _ : Fin n => 1) hd)), ∃ m, 1 ≤ m ∧ ∀ u ∈ PositivityTheory.Lbc.KM k n (Zls.Km k n m) (fun _ : Fin n => 1) hd, jac (stdBlocks (fun _ : Fin n => 1) hd) π u w = w := by
  first | exact @GlobalTheory.CompanionTheory.JacSmooth.jac_fixed_of_smooth | exact GlobalTheory.CompanionTheory.JacSmooth.jac_fixed_of_smooth | (intros; apply GlobalTheory.CompanionTheory.JacSmooth.jac_fixed_of_smooth <;> assumption)
end _root_.GlobalTheory.T
