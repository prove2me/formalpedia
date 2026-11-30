-- Prove2me | solution 1 for GlobalTheory.T.finite_dim_coefficients_finite_determining
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:31:07.524821+00:00
-- url     : https://prove2.me/submissions/a8b8868b-ff8d-49ce-a533-917dd5c10395

import Mathlib
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_ad.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDeterminingStatement
import Theorems.hex_9c.hex_5f.Thm_GlobalTheory_CompanionTheory_CTFin_UniSol_coeffSpan_unisolvent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K W : Type) [Group K] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ K W), ∃ S : Finset K, ∀ c ∈ GlobalTheory.Published.AutFin.coeffSpan ρ, (∀ κ ∈ S, c κ = 0) → c = 0 := by
  first | exact @GlobalTheory.CompanionTheory.CTFin.UniSol.coeffSpan_unisolvent | exact GlobalTheory.CompanionTheory.CTFin.UniSol.coeffSpan_unisolvent | (intros; apply GlobalTheory.CompanionTheory.CTFin.UniSol.coeffSpan_unisolvent <;> assumption)
end _root_.GlobalTheory.T
