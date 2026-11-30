-- Prove2me | solution 1 for GlobalTheory.T.jacquet_cuspidal_support_of_functional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:41:50.7432+00:00
-- url     : https://prove2.me/submissions/26f4cc34-9507-4ecf-9fb5-214bbd87661a

import Mathlib
import Definitions.hex_03.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetCuspidalSupportOfFunctional
import Definitions.hex_08.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_GenericPrincipalSeries_GenericPrincipalSeries
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_31.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetCuspidalSupportOfFunctionalStatement
import Theorems.hex_f8.hex_52.Thm_GlobalTheory_CompanionTheory_CharTensor_chartotensor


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
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) (ξ : Fin n → (kˣ →* ℂˣ)) (hξ : ∀ a, IsSmoothChar (ξ a)) (hd : ∑ a, (IrrGL.ofChar (ξ a) (hξ a)).1 = n) (f : Jacquet π (unipRad k (stdBlocks (fun a => (IrrGL.ofChar (ξ a) (hξ a)).1) hd)) →ₗ[ℂ] ℂ), f ≠ 0 → (∀ t w, f (jac (stdBlocks (fun a => (IrrGL.ofChar (ξ a) (hξ a)).1) hd) π t w) = PositivityTheory.Lbc.torusChar ξ t * f w) → ∃ g : (jac (stdBlocks (fun a => (IrrGL.ofChar (ξ a) (hξ a)).1) hd) π).IntertwiningMap (piTensor fun a => (IrrGL.ofChar (ξ a) (hξ a)).rep), ∃ w, g w ≠ 0 := by
  first | exact @GlobalTheory.CompanionTheory.CharTensor.chartotensor | exact GlobalTheory.CompanionTheory.CharTensor.chartotensor | (intros; apply GlobalTheory.CompanionTheory.CharTensor.chartotensor <;> assumption)
end _root_.GlobalTheory.T
