-- Prove2me | solution 1 for GlobalTheory.T.formal_linear_term_composition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:28:58.765293+00:00
-- url     : https://prove2.me/submissions/817928a5-6070-4662-867c-b5b515163c1d

import Mathlib
import Definitions.hex_20.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalLinearTermComposition
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_07.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalLinearTermCompositionStatement
import Theorems.hex_bb.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Conj_lin_comp_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (φ ψ : Pt R 1 d), (∀ i, constantCoeff (φ i) = 0) → (∀ i, constantCoeff (ψ i) = 0) → lin (comp1 φ ψ) 1 = lin φ 1 * lin ψ 1 ∧ lin (pt R (n := 1) d 0) 1 = 1 ∧ ∀ p : ℕ, 1 ≤ p → lin (comp1 φ (ptPow R d p 0)) p = lin φ 1 ∧ lin (comp1 φ (comp1 ψ (ptPow R d p 0))) p = lin φ 1 * lin ψ 1 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Conj.lin_comp_chain | exact GlobalTheory.CompanionTheory.Ar.Conj.lin_comp_chain | (intros; apply GlobalTheory.CompanionTheory.Ar.Conj.lin_comp_chain <;> assumption)
end _root_.GlobalTheory.T
